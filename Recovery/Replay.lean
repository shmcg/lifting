import Lean.CoreM
import Lean.Replay

/-!
Replay the proof package in a single kernel environment. This is the
same kernel replay operation used by leanchecker, with the external
dependencies loaded just once. All package modules are ordinary Lean
files and store their declarations in a single .olean part.
-/

open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo := [`Lifting.Arbitrary, `Lifting.Balanced, `Lifting.Sparse, `Lifting.Sampling, `Lifting.Strengthening, `Lifting.Analytic]
  let mut seen : NameSet := {}
  let mut external := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let file ← findOLean name
    if (← (OLeanLevel.private.adjustFileName file).pathExists) then
      throw <| IO.userError s!"Expected a single object file for {name}"
    let parts ← readModuleDataParts #[file]
    let some (data, _) := parts[0]? | throw <| IO.userError s!"Failed to load {name}"
    for imp in data.imports do
      if (`Lifting).isPrefixOf imp.module then
        todo := imp.module :: todo
      else if !external.contains imp then
        external := external.push imp
    for key in data.constNames, ci in data.constants do
      constants := constants.insert key ci
  IO.println s!"Replaying {constants.size} declarations from {seen.toList.length} modules."
  let env ← importModules external {} 0
  discard <| env.toKernelEnv.replay constants
  IO.println "Lean kernel replay passed."
