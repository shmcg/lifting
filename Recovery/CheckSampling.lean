import Lifting.Sampling

-- Public theorems and the uniform-marginal strengthening.
#check Arbitrary.Sampling.two_way
#check Arbitrary.Sampling.selector_two_way
#check Arbitrary.Sampling.five_two_way
#check Arbitrary.Sampling.recover_uniform
#check Arbitrary.Sampling.recover_protocol
#check Arbitrary.Sampling.joint_to_protocol
#check Arbitrary.Sampling.individual_to_joint
#check Arbitrary.Sampling.S_le_U

-- Definitions at the two ends of the reductions.
#print Arbitrary.Sampling.Prepared
#print Arbitrary.Sampling.LocalIso
#print Arbitrary.Sampling.CanSample
#print Arbitrary.Sampling.QuantumWitness
#print Arbitrary.Sampling.Q
#print Arbitrary.Sampling.Witness
#print Arbitrary.Sampling.fits
#print Arbitrary.Sampling.prices
#print Arbitrary.Sampling.cost
#print Arbitrary.Sampling.lg
#print Arbitrary.Sampling.lift
#print Arbitrary.Sampling.tv₂

#print axioms Arbitrary.Sampling.Prepared.normalized
#print axioms Arbitrary.Sampling.Prepared.factor
#print axioms Arbitrary.Sampling.Prepared.rank_realify
#print axioms Arbitrary.Sampling.CanSample.amplitude
#print axioms Arbitrary.Sampling.orthogonal_factorization
#print axioms Arbitrary.Sampling.canSample_of_amplitude
#print axioms Arbitrary.Sampling.amplitude_factors
#print axioms Arbitrary.Sampling.CanSample.factors
#print axioms Arbitrary.Sampling.tv_eq
#print axioms Arbitrary.Sampling.tv₂_eq
#print axioms Arbitrary.Sampling.push_lift
#print axioms Arbitrary.Sampling.tv₂_lift
#print axioms Arbitrary.Sampling.lift_uniform
#print axioms Arbitrary.Sampling.trim
#print axioms Arbitrary.Sampling.normalize
#print axioms Arbitrary.Sampling.recovery_cutoff
#print axioms Arbitrary.Sampling.Q_attained
#print axioms Arbitrary.Sampling.cost_attained
#print axioms Arbitrary.Sampling.S_le_U
#print axioms Arbitrary.Sampling.rank_lift
#print axioms Arbitrary.Sampling.simulate
#print axioms Arbitrary.Sampling.Bias.root_budget
#print axioms Arbitrary.Sampling.sparse_budget
#print axioms Arbitrary.Sampling.individual_to_joint
#print axioms Arbitrary.Sampling.joint_to_protocol
#print axioms Arbitrary.Sampling.individual_to_protocol
#print axioms Arbitrary.Sampling.recover_protocol
#print axioms Arbitrary.Sampling.recover_uniform
#print axioms Arbitrary.Sampling.protocol_to_joint
#print axioms Arbitrary.Sampling.two_way
#print axioms Arbitrary.Sampling.selector_coefficient
#print axioms Arbitrary.Sampling.selector_two_way
#print axioms Arbitrary.Sampling.five_two_way
