import Lifting.Analytic

-- The sharp positive exponent
#print BaseLimit.HC
#print BaseLimit.threshold
#print BaseLimit.Indicators
#print BaseLimit.Factors

#check BaseLimit.threshold_least
#check BaseLimit.threshold_lt_of_indicators
#check BaseLimit.sharp_exponent
#check BaseLimit.selector_lower
#check BaseLimit.selector_upper
#check BaseLimit.selector_threshold
#check BaseLimit.selector_exponent
#check MaskedIP.rectangle
#check MaskedIP.obstruction

#print axioms BaseLimit.threshold_least
#print axioms BaseLimit.threshold_lt_of_indicators
#print axioms BaseLimit.sharp_exponent
#print axioms BaseLimit.selector_lower
#print axioms BaseLimit.selector_upper
#print axioms BaseLimit.selector_threshold
#print axioms BaseLimit.selector_exponent
#print axioms MaskedIP.rectangle
#print axioms MaskedIP.obstruction

-- Pointwise information and joint transcript sampling
#print Pointwise.Search
#print Pointwise.Reads
#print Pointwise.Runs
#print Pointwise.Computes
#print Pointwise.Private
#print Pointwise.internal
#print Pointwise.logInfo
#print Pointwise.transcriptIC
#print Pointwise.queryCosts
#print Pointwise.infoCosts
#print Pointwise.Q
#print Pointwise.IC

#check Pointwise.meanWidth
#check Pointwise.logInfo_eq
#check Pointwise.sample_every_fiber
#check Pointwise.joint_transcript
#check Pointwise.finite_budget
#check Pointwise.information_of_recovery
#check Pointwise.pointwise_information

#print axioms Pointwise.meanWidth
#print axioms Pointwise.logInfo_eq
#print axioms Pointwise.sample_every_fiber
#print axioms Pointwise.joint_transcript
#print axioms Pointwise.finite_budget
#print axioms Pointwise.information_of_recovery
#print axioms Pointwise.pointwise_information

-- PSD rank of the odd-clique slack
#print CliquePSD.H
#print CliquePSD.shifted
#print CliquePSD.Factors
#print CliquePSD.psdRank
#print CliquePSD.independentRank

#check CliquePSD.min_entrywise
#check CliquePSD.independent_linear
#check CliquePSD.slack_separation

#print axioms CliquePSD.min_entrywise
#print axioms CliquePSD.independent_linear
#print axioms CliquePSD.slack_separation

-- Check all declarations in the new modules, including auxiliary lemmas.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`Lifting.Analytic).isPrefixOf mod then continue
    modules := modules + 1
    for key in data.constNames do
      decls := decls + 1
      for name in ← collectAxioms key do
        unless allowed.contains name do
          throwError "Unexpected axiom {name} in {key} (module {mod})"
  if modules == 0 || decls == 0 then throwError "No analytic declarations found"
  logInfo m!"Axiom check passed for {decls} declarations across {modules} modules."
