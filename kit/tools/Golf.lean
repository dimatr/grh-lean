import Lean
open Lean Elab Command Frontend

/-! Proof replacement: elaborate a file command by command; before each theorem/lemma whose proof is
`:= <term>` (no `where`), try `:= by <tac>` for each candidate tactic in the elaboration state just
before it, with a heartbeat cap. Output per success: `start<TAB>stop<TAB>decl<TAB>tactic` where
start..stop is the byte range of the original `:= …` value. The original command is then
elaborated as usual, so later declarations see the unchanged file.
args: file  tac1|tac2|...  [maxHeartbeats] -/

partial def findKind (k : SyntaxNodeKind) (s : Syntax) : Option Syntax :=
  if s.getKind == k then some s else s.getArgs.findSome? (findKind k)

partial def byBlocks (s : Syntax) (acc : Array Syntax := #[]) : Array Syntax :=
  let acc := if s.getKind == ``Lean.Parser.Term.byTactic then acc.push s else acc
  s.getArgs.foldl (fun a c => byBlocks c a) acc

/-- errors in the message log, including those of (asynchronous) snapshot tasks such as theorem
bodies, which do not reach `messages` directly -/
def hasErr (s : Command.State) : Bool :=
  s.messages.toList.any (fun m => m.severity == .error || m.data.hasSyntheticSorry) ||
  s.snapshotTasks.any fun t => t.get.getAll.any fun sn =>
    sn.diagnostics.msgLog.toList.any fun m => m.severity == .error || m.data.hasSyntheticSorry

def allMsgs (s : Command.State) : List Message :=
  s.messages.toList ++ (s.snapshotTasks.toList.flatMap fun t =>
    t.get.getAll.toList.flatMap fun sn => sn.diagnostics.msgLog.toList)

def isProofDecl (cmd : Syntax) : Bool :=
  (findKind ``Lean.Parser.Command.theorem cmd).isSome ||
  (cmd.getKind.toString.endsWith "lemma") ||
  (cmd.getArgs.any fun a => a.getKind.toString.endsWith "lemma") ||
  (findKind `lemma cmd).isSome

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let path := args[0]!
  let tacs := (args[1]!.splitOn "|")
  let hb := (args[2]?.bind String.toNat?).getD 200000
  let subMode := args[3]? == some "sub"
  let input ← IO.FS.readFile path
  let opts : Options := Options.empty
    |>.insert `maxHeartbeats (.ofNat 4000000) |>.insert `autoImplicit (.ofBool false)
    |>.insert `relaxedAutoImplicit (.ofBool false) |>.insert `maxSynthPendingDepth (.ofNat 3)
    |>.insert `Elab.async (.ofBool false) |>.insert `pp.unicode.fun (.ofBool true)
  let inputCtx := Parser.mkInputContext input path
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx
  let mut st : Frontend.State := { commandState := Command.mkState env messages opts, parserState, cmdPos := parserState.pos }
  let fctx : Frontend.Context := { inputCtx }
  let mut nDecl := 0
  let mut tried := 0
  repeat
    let s := st.commandState
    let scope := s.scopes.head!
    let pmctx : Parser.ParserModuleContext := { env := s.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (cmd, _, _) := Parser.parseCommand inputCtx pmctx st.parserState s.messages
    if Parser.isTerminalCommand cmd then break
    if isProofDecl cmd then
      if let some dv := findKind ``Lean.Parser.Command.declValSimple cmd then
        if dv[3].isNone || dv[3].getNumArgs == 0 then   -- no `where`
        if let (some a, some b, some c0) := (dv.getPos?, dv.getTailPos?, cmd.getPos?) then
          if b.byteIdx - a.byteIdx > 24 then   -- `:= by exact foo x` or longer; shorter has nothing to gain
          nDecl := nDecl + 1
          let declName := (findKind ``Lean.Parser.Command.declId cmd).map (·[0].getId) |>.getD .anonymous
          let pre := String.Pos.Raw.extract input c0 a
          for tac in tacs do
            tried := tried + 1
            let vtext := pre ++ ":= by " ++ tac
            let vctx := Parser.mkInputContext vtext path
            let (vcmd, _, vlog) := Parser.parseCommand vctx pmctx { pos := 0 } {}
            if vlog.hasErrors then continue
            let s0 := { s with messages := {}, scopes := { scope with opts := scope.opts.insert `maxHeartbeats (.ofNat hb) } :: s.scopes.tail }
            let cctx : Command.Context := { fileName := path, fileMap := vctx.fileMap, snap? := none, cancelTk? := none }
            let r ← ((elabCommandTopLevel vcmd).run cctx |>.run s0).toBaseIO
            match r with
            | .ok ((), s1) =>
              if !hasErr s1 then
                -- library search: report the term it found, not the search tactic
                let mut repl := tac
                if tac.endsWith "?" then
                  let mut sugg := ""
                  for m in allMsgs s1 do
                    let t ← m.data.toString
                    if let some i := (t.splitOn "Try this: ")[1]? then
                      sugg := (i.splitOn "\n")[0]!
                  if sugg.isEmpty then continue
                  repl := sugg
                IO.println s!"{a.byteIdx}\t{b.byteIdx}\t{declName}\t{repl}"
                (← IO.getStdout).flush
                break
            | .error _ => pure ()
      -- sub-proof level: each `by` block inside the value, last first; keep a replacement if the
      -- whole declaration still elaborates
      if subMode then
      if let some dv := findKind ``Lean.Parser.Command.declValSimple cmd then
        if let (some c0, some c1) := (cmd.getPos?, cmd.getTailPos?) then
          let declName := (findKind ``Lean.Parser.Command.declId cmd).map (·[0].getId) |>.getD .anonymous
          let blocks := (byBlocks dv).filterMap fun b => match b.getPos?, b.getTailPos? with
            | some p, some q => if q.byteIdx - p.byteIdx > 12 then some (p.byteIdx, q.byteIdx) else none
            | _, _ => none
          let blocks := blocks.qsort (fun x y => x.1 > y.1)
          let mut cur := String.Pos.Raw.extract input c0 c1      -- current declaration text
          let mut edits : Array (Nat × Nat × String) := #[]       -- accepted (start, stop, tac) in file bytes
          for (p, q) in blocks do
            -- skip blocks inside an already replaced one
            if edits.any (fun (a, b, _) => a ≤ p && q ≤ b) then continue
            -- offset of p in cur: edits so far all lie at positions ≥ p (we go last first),
            -- except those containing… none (skipped above); shift q by edits inside [p, q]
            let delta : Int := edits.foldl (fun d (a, b, t) => if p ≤ a && b ≤ q then
              d + (("by " ++ t).utf8ByteSize : Int) - ((b - a : Nat) : Int) else d) 0
            let lo := p - c0.byteIdx
            let hi := ((q - c0.byteIdx : Nat) : Int) + delta
            for tac in tacs do
              tried := tried + 1
              let vtext := String.Pos.Raw.extract cur 0 ⟨lo⟩ ++ "by " ++ tac ++
                String.Pos.Raw.extract cur ⟨hi.toNat⟩ ⟨cur.utf8ByteSize⟩
              let vctx := Parser.mkInputContext vtext path
              let (vcmd, _, vlog) := Parser.parseCommand vctx pmctx { pos := 0 } {}
              if vlog.hasErrors then continue
              let s0 := { s with messages := {}, scopes := { scope with opts := scope.opts.insert `maxHeartbeats (.ofNat hb) } :: s.scopes.tail }
              let cctx : Command.Context := { fileName := path, fileMap := vctx.fileMap, snap? := none, cancelTk? := none }
              let r ← ((elabCommandTopLevel vcmd).run cctx |>.run s0).toBaseIO
              if let .ok ((), s1) := r then
                if !hasErr s1 then
                  if ("by " ++ tac).utf8ByteSize < (hi.toNat - lo) then
                    cur := vtext
                    edits := edits.push (p, q, tac)
                    IO.println s!"SUB\t{p}\t{q}\t{declName}\t{tac}"
                    (← IO.getStdout).flush
                    break
    -- elaborate the original command
    let (_, st') ← ((Frontend.processCommand).run fctx).run st
    st := st'
  IO.eprintln s!"decls {nDecl}, attempts {tried}"
