import Lifting.Collision
import Lean.Util.CollectAxioms

/-!
The statements and transitive axiom dependencies of the public results.
Run with `lake env lean CheckCollision.lean`.
-/

#check Collision.hierarchy
#check Collision.strict
#check Collision.triple_vs_pair
#check Collision.geometric_gap
#check Collision.dimension_hierarchy
#check Collision.ordinary_psd
#check Collision.oneHoleStrong

#print axioms Collision.Cost.total
#print axioms Collision.Cost.succ
#print axioms Collision.upper
#print axioms Collision.oneHoleStrong
#print axioms Collision.lower
#print axioms Collision.hierarchy
#print axioms Collision.strict
#print axioms Collision.triple_vs_pair
#print axioms Collision.witness_iff
#print axioms Collision.dimension_lower
#print axioms Collision.dimension_upper
#print axioms Collision.dimension_hierarchy
#print axioms Collision.ordinary_psd
#print axioms Collision.geometric_gap

-- Scan the whole collision development, including lemmas outside the list.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Lifting.Collision).isPrefixOf mod do continue
    modules := modules + 1
    for decl in data.constants do
      unless decl.isTheorem || decl.isAxiom do continue
      for ax in (← collectAxioms decl.name) do
        unless allowed.contains ax do
          throwError "{decl.name} in {mod} depends on unexpected axiom {ax}"
      checked := checked + 1
  if checked == 0 then throwError "No collision theorems found"
  logInfo m!"Axiom audit passed for {checked} theorem and axiom declarations in {modules} modules."
