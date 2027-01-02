import Lifting.PHCC

/-!
# Symmetric AND lifts

Check the statements in THEOREMS.md using only the public import. The
circuit substitution needs no geometric assumptions. The converse uses
tensor prices in characteristics two and three.
-/

open PHCC

variable (F : ℕ → ℕ → Bool)

example (h : PolyQuery 0 F) : intersection F ∈ PHcc :=
  h.to_quasi.lift_and

example (g₂ : Geometry 2) (g₃ : Geometry 3) :
    intersection F ∈ PHcc ↔ PolyQuery 0 F :=
  (intersection_classification g₂ g₃ F).1

example (g₂ : Geometry 2) (g₃ : Geometry 3) :
    intersection F ∈ PHcc ↔ ShortPeriod F 1 :=
  intersection_iff g₂ g₃ F

example (g₂ : Geometry 2) (g₃ : Geometry 3) :
    intersection F ∈ PHcc ↔ intersection F ∈ Sigma2cc ∩ Pi2cc :=
  (second_level_iff g₂ g₃ F).symm

/-! Axiom checks from the standalone Lean companion. -/
#print axioms PHCC.price_rigidity
#print axioms PHCC.rigid_nat
#print axioms PHCC.gadget_padded_reduction
#print axioms PHCC.window_alternative
#print axioms PHCC.coprime_periods
#print axioms PHCC.period_of_approximants
#print axioms PHCC.finite_lower
#print axioms PHCC.rc_upper
#print axioms PHCC.poly_upper
#print axioms PHCC.space_upper
#print axioms PHCC.ph_classification
#print axioms PHCC.polynomial_classification
#print axioms PHCC.modular_classification
#print axioms PHCC.symmetric_lifts
#print axioms PHCC.intersection_classification
#print axioms PHCC.intersection_modular
#print axioms PHCC.strict_separation
#print axioms PHCC.inner_product
#print axioms PHCC.majority
#print axioms PHCC.middle
#print axioms PHCC.majority_not_ac03_parity
#print axioms PHCC.majority_not_parity_layer
#print axioms PHCC.middle_not_parity_layer
#print axioms PHCC.Influence.sensitivity_eq
#print axioms PHCC.Influence.sensitivity_walsh_one
#print axioms PHCC.Influence.sensitivity_walsh_two
#print axioms PHCC.sensitivity_classification
#print axioms PHCC.query_ph_lifting
#print axioms PHCC.query_mod_lifting
#print axioms PHCC.qc_degree
#print axioms PHCC.rc_pointwise
#print axioms PHCC.boost_fix
#print axioms PHCC.degree_sim
#print axioms PHCC.rank_sim
#print axioms PHCC.degree_rank_circuits
#print axioms PHCC.two_prime_criterion
#print axioms PHCC.poly_mod_classification
#print axioms PHCC.poly_mod_necessary_minimal
#print axioms PHCC.parity_profile_mod_iff
#print axioms PHCC.parity_profile_iff
#print axioms PHCC.qc_degree_sharp
#print axioms PHCC.signed_rectangle_rank
#print axioms PHCC.rc_pointwise_sharp
#print axioms PHCC.Influence.maxInfluence_zero
#print axioms PHCC.Influence.maxInfluence_eq
#print axioms PHCC.Influence.sensitivity_eq_mul_max
#print axioms PHCC.smallMaxInfluence_iff
#print axioms PHCC.small_iff_real
#print axioms PHCC.large_not_small
#print axioms PHCC.Sigma2At.to_rc
#print axioms PHCC.sigma2_subset_ph
#print axioms PHCC.pi2_subset_ph
#print axioms PHCC.sigma2_iff_partition
#print axioms PHCC.BatchNPAt.sigma2
#print axioms PHCC.BatchNPAt.complement
#print axioms PHCC.parallel_subset_second
#print axioms PHCC.threshold_queries
#print axioms PHCC.threshold_decoder
#print axioms PHCC.threshold_batch
#print axioms PHCC.threshold_protocols
#print axioms PHCC.levelTwoCost_le
#print axioms PHCC.threshold_verifiers
#print axioms PHCC.central_parallel
#print axioms PHCC.small_influence_second
#print axioms PHCC.parallel_intersection_iff
#print axioms PHCC.second_level_iff
#print axioms PHCC.maximum_influence_iff
#print axioms PHCC.large_influence_outside_ph
#print axioms PHCC.large_influence_escapes_every_depth
#print axioms PHCC.corollary_3
#print axioms PHCC.finite_tail_binary
#print axioms PHCC.rank_sample
#print axioms PHCC.overlap_tail
#print axioms PHCC.carry_group
#print axioms PHCC.residue_rank
#print axioms PHCC.Joint.map₂
#print axioms PHCC.Count.counting
#print axioms PHCC.modular_overlap
#print axioms PHCC.shift_decode
#print axioms PHCC.counting_window
#print axioms PHCC.PRankAt.padded
#print axioms PHCC.sharp_rigid
#print axioms PHCC.quantitative_period
#print axioms PHCC.tail_guard
#print axioms PHCC.tail_degree
#print axioms PHCC.central_degree
#print axioms PHCC.dyadic_lifting
#print axioms PHCC.three_rank
#print axioms PHCC.PRankAt.three_exact
#print axioms PHCC.finite_lifting
#print axioms PHCC.RandomRank.uniform
#print axioms PHCC.deg_iff_multilinear
#print axioms PHCC.rank_witness
#print axioms PHCC.degree_witness
#print axioms PHCC.PDegreeEps.bound
#print axioms PHCC.profileDegree_one
#print axioms PHCC.quantitative_lifting
#print axioms PHCC.quantitative_lifting_third
#print axioms PHCC.quantitative_lifting_three
#print axioms PHCC.intersection_lifting
