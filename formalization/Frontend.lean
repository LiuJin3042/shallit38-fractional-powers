import LeanExport.Basic
import Lean.Elab.Frontend
open Lean
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let inputFile := args.headD "Complete.lean"
  let source ← IO.FS.readFile inputFile
  let err ← IO.getStderr
  enableInitializersExecution
  let some env ← IO.withStdout err (Lean.Elab.runFrontend source {} inputFile `Complete (trustLevel := 0))
    | return 1
  let roots := [`Shallit.classification, `Shallit.above, `Shallit.ferudun_window,
                `Shallit.no_patterns, `Shallit.ternary, `Shallit.low_iff, `SourceAudit.bridge, `SourceAudit.exact_classification, `SourceAudit.exact_negative,
                `Circular.binary, `Circular.high, `Circular.fixed_no, `Circular.fixed_finite,
                `Circular.fixed, `Circular.universal, `Circular.infinite_no, `Circular.empty_yes]
  for n in roots do
    let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"missing theorem {n}"
  LeanExport.dumpEnv env (some roots)
  return 0



