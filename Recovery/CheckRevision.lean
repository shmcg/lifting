import Lifting.Revision

/-! Run after `lake build Lifting.Revision` with `lake env lean Recovery/CheckRevision.lean`. -/

#print BaseLimit.HC
#print BaseLimit.threshold
#print BaseLimit.Indicators
#print BaseLimit.Factors
#print Arbitrary.PositiveRecovery
#check BaseLimit.sharp_exponent_one
#check BaseLimit.selector_exponent_one
#check BaseLimit.positive_recovery_two
#print axioms BaseLimit.sharp_exponent_one
#print axioms BaseLimit.selector_exponent_one
#print axioms BaseLimit.positive_recovery_two

#print PartitionGap.Total
#print PartitionGap.Query
#print PartitionGap.Comm
#print PartitionGap.queryBound
#print PartitionGap.commBound
#print PartitionGap.δ
#check SelectorPower.gadget_eq
#check PartitionGap.separations
#print axioms PartitionGap.separations

#print CliquePSD.CommonSDP
#print CliquePSD.NearOrder
#print CliquePSD.rankUp
#check CliquePSD.common_even_exact
#check CliquePSD.rankUp_attained
#check CliquePSD.rankUp_curve
#check CliquePSD.rankUp_at_inverse_square
#check CliquePSD.slack_separation
#print axioms CliquePSD.common_even_exact
#print axioms CliquePSD.rankUp_attained
#print axioms CliquePSD.rankUp_curve
#print axioms CliquePSD.slack_separation

-- Include private declarations and helper definitions, not just the headline theorems.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for groupName in [`Lifting.Analytic, `Lifting.Revision] do
    let mut modules : Nat := 0
    let mut decls : Nat := 0
    for mod in env.header.moduleNames, data in env.header.moduleData do
      if !groupName.isPrefixOf mod then continue
      modules := modules + 1
      for key in data.constNames do
        decls := decls + 1
        for name in ← collectAxioms key do
          unless allowed.contains name do
            throwError "Unexpected axiom {name} in {key} (module {mod})"
    if modules == 0 || decls == 0 then throwError "No {groupName} declarations found"
    logInfo m!"{groupName} axiom audit passed for {decls} declarations across {modules} modules."
