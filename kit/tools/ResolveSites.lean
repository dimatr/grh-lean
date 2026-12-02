import Lean
open Lean Elab

partial def go (leaves : List String) (fm : FileMap) (ctx? : Option ContextInfo) (t : InfoTree) :
    StateT (Std.HashSet String) IO Unit := do
  match t with
  | .context pctx t' => go leaves fm (pctx.mergeIntoOuter? ctx?) t'
  | .node info cs =>
    if let (some ctx, .ofTermInfo ti) := (ctx?, info) then
      if let some tp := ti.stx.getTailPos? then
        try
          let e ← (ctx.runMetaM ti.lctx (instantiateMVars ti.expr) : IO Expr)
          if let some c := e.getAppFn.constName? then
            if let .str _ l := c then
              if leaves.contains l then
                let p := fm.toPosition tp
                modify (·.insert s!"{p.line}:{p.column}\t{l}\t{c}")
        catch _ => pure ()
    for c in cs do go leaves fm ctx? c
  | .hole _ => pure ()

unsafe def main (args : List String) : IO Unit := do
  let path := args[0]!
  let leaves := (args[1]!.splitOn ",")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile path
  let opts : Options := Options.empty
    |>.insert `maxHeartbeats (.ofNat 4000000) |>.insert `autoImplicit (.ofBool false)
    |>.insert `relaxedAutoImplicit (.ofBool false) |>.insert `maxSynthPendingDepth (.ofNat 3)
    |>.insert `Elab.async (.ofBool false) |>.insert `pp.unicode.fun (.ofBool true)
  let inputCtx := Parser.mkInputContext input path
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header opts messages inputCtx
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState
  let mut out : Std.HashSet String := {}
  for t in s.commandState.infoState.trees do
    let ((), st) ← (go leaves inputCtx.fileMap none t).run out
    out := st
  for m in s.commandState.messages.toList do
    if m.severity == .error then IO.eprintln s!"ERR {m.pos.line}:{m.pos.column} {(← m.data.toString).take 200}"
  for l in out.toArray.qsort (· < ·) do IO.println l
