import Lean.CoreM
import Lean.Replay

/-!
Replay the recovery and quantum proofs together. This is the
same kernel replay operation used by leanchecker, with the external
dependencies loaded just once. For files using Lean's module system,
replay the full private data, including proofs and auxiliary declarations.
-/

open Lean

/-- Lean writes either one complete object or three ordered, interdependent
parts. Use the header to decide which format to load. Missing parts must fail
the audit, since the exported view alone can omit proofs. -/
private unsafe def readFullData (name : Name) : IO ModuleData := do
  let file ← findOLean name
  let (data, base) ← readModuleData file
  unless data.isModule do return data
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  let (_, region) ← CompactedRegion.read (α := ModuleData) server #[base]
  let (full, _) ← CompactedRegion.read (α := ModuleData) priv #[base, region]
  return full

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo := [`Lifting.Arbitrary, `Lifting.Balanced, `Lifting.Sparse,
    `Lifting.Sampling, `Lifting.Strengthening, `Lifting.Quantum, `Lifting.Revision]
  let mut seen : NameSet := {}
  let mut external := #[]
  let mut constants : Std.HashMap Name ConstantInfo := {}
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let data ← readFullData name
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
