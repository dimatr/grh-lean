import Lean
open Lean Elab

/-! Parse-check Lean files against one imported environment (default `Main`), cheaply:
declarations are elaborated with maxHeartbeats := 1, so they fail at once, while commands that
change the parser state (open, namespace, section, notation, …) still take effect.
stdin: one file path per line. stdout: `path<TAB>line:col<TAB>message` for parse errors only. -/

def isParseError (s : String) : Bool :=
  s.startsWith "unexpected " || s.startsWith "expected " || (s.splitOn "; expected").length > 1

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let root := (args.head?.getD "Main").toName
  let opts : Options := Options.empty
    |>.insert `maxHeartbeats (.ofNat 1) |>.insert `autoImplicit (.ofBool false)
    |>.insert `relaxedAutoImplicit (.ofBool false) |>.insert `Elab.async (.ofBool false)
  let env ← importModules #[{ module := root }] opts (loadExts := true)
  IO.eprintln s!"imported {root}"
  let stdin ← IO.getStdin
  repeat
    let raw ← stdin.getLine
    let line : String := String.ofList (raw.toList.filter (· != '\n'))
    if line.isEmpty then break
    let input ← IO.FS.readFile line
    let inputCtx := Parser.mkInputContext input line
    let (_, parserState, _) ← Parser.parseHeader inputCtx
    let cmdState := Command.mkState env {} opts
    let s ← IO.processCommands inputCtx parserState cmdState
    for m in s.commandState.messages.toList do
      if m.severity == .error then
        let t ← m.data.toString
        if isParseError t then
          IO.println s!"{line}\t{m.pos.line}:{m.pos.column}\t{(t.replace "\n" " ").take 120}"
    IO.println s!"{line}\tDONE"
    (← IO.getStdout).flush
