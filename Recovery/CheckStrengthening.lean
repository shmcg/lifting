import Lifting.Strengthening

-- The theorem statements, with quantifiers and constants visible.
#check Arbitrary.rectangle_obstruction
#check Arbitrary.profile_eq_fiber
#check Arbitrary.Fixed.fixed_transfer
#check Arbitrary.Fixed.fixed_scope_instance
#check Arbitrary.Fixed.factorization
#check Arbitrary.Fixed.Scopes.unchanged
#check Arbitrary.Fixed.Scopes.range_relabel
#check Arbitrary.Fixed.fixed_scope_lower_bounds
#check Arbitrary.Fixed.all_instances_lower_bounds
#check Arbitrary.Fixed.fixed_scope_factor
#check Arbitrary.Fixed.xor3_lower
#check Arbitrary.Fixed.sat3_lower
#check CliqueLP.integral_optimum
#check CliqueLP.commonLP_tradeoff
#check CliqueLP.linear_error
#check CliqueLP.subexponential_iff

-- Definitions at the interfaces, including the precise external CSP input.
#print Arbitrary.Combinatorial
#print Balanced.Swap.DegreeLT
#print Balanced.Positive.Conical
#print Arbitrary.Fixed.Formulates
#print Arbitrary.Fixed.CommonLP
#print Arbitrary.Fixed.CommonSDP
#print Arbitrary.Fixed.FormulationFactorization
#print Arbitrary.Fixed.BCK
#print Arbitrary.Fixed.SupportsPairwiseUniform
#print Arbitrary.Fixed.PseudoExpectation
#print Arbitrary.Fixed.Scopes
#print Arbitrary.Fixed.Scopes.relabel
#print Arbitrary.Fixed.Scopes.table
#print Arbitrary.Fixed.FactorLower
#print CliqueLP.crossing
#print CliqueLP.CommonLP
#print CliqueLP.L

-- A proposition passed as an argument is visible above and is not a new axiom.
#print axioms Arbitrary.rectangle_obstruction
#print axioms Arbitrary.profile_eq_fiber
#print axioms Arbitrary.Fixed.fixed_transfer
#print axioms Arbitrary.Fixed.fixed_scope_instance
#print axioms Arbitrary.Fixed.factorization
#print axioms Arbitrary.Fixed.Scopes.unchanged
#print axioms Arbitrary.Fixed.Scopes.range_relabel
#print axioms Arbitrary.Fixed.fixed_scope_lower_bounds
#print axioms Arbitrary.Fixed.all_instances_lower_bounds
#print axioms Arbitrary.Fixed.fixed_scope_factor
#print axioms Arbitrary.Fixed.xor3_lower
#print axioms Arbitrary.Fixed.sat3_lower
#print axioms CliqueLP.integral_optimum
#print axioms CliqueLP.commonLP_tradeoff
#print axioms CliqueLP.linear_error
#print axioms CliqueLP.subexponential_iff

-- Check all declarations in the new modules, including auxiliary lemmas.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !(`Lifting.Strengthening).isPrefixOf mod then continue
    modules := modules + 1
    for key in data.constNames do
      decls := decls + 1
      for name in ← collectAxioms key do
        unless allowed.contains name do
          throwError "Unexpected axiom {name} in {key} (module {mod})"
  if modules == 0 || decls == 0 then throwError "No strengthening declarations found"
  logInfo m!"Axiom check passed for {decls} declarations across {modules} modules."
