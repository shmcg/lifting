import Lifting.Balanced

-- Print the conclusions, then list the transitive axiom dependencies.
#check Balanced.characterization
#check Balanced.positive_iff_sos
#check Balanced.uniform_sos
#check Balanced.exists_positive_fourier_iff_rank
#check Balanced.six_recovery

#print axioms Balanced.characterization
#print axioms Balanced.profile_eq_fiber
#print axioms Balanced.fiber_nonempty
#print axioms Balanced.signed_iff_spectral
#print axioms Balanced.spectral_iff_norm
#print axioms Balanced.exists_signed_iff_rank
#print axioms Balanced.Signed.recovery
#print axioms Balanced.Signed.gamma_bound
#print axioms Balanced.Signed.matrix_bound
#print axioms Balanced.exists_split_iff_rank
#print axioms Balanced.exists_positive_iff_rank
#print axioms Balanced.exists_positive_fourier_iff_rank
#print axioms Balanced.exists_conical_iff_rank
#print axioms Balanced.Gadget.paired_contraction
#print axioms Balanced.Swap.fourth
#print axioms Balanced.Swap.remove_floor
#print axioms SmoothLift.smoothing_uniform
#print axioms Balanced.uniform_sos
#print axioms Balanced.exists_sos_iff_rank
#print axioms Balanced.positive_iff_sos
#print axioms Balanced.parity_rectangle
#print axioms Balanced.six_recovery
