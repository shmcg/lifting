import Lifting.All
import Lean.Util.CollectAxioms

/-!
# Checking the main results

Run `lake env lean Check.lean` after `lake build`. In an editor, follow any
name below to its proof. The final command checks the entire local theorem
collection, including results outside this list.
-/

open Cslib.Communication

-- Balanced Index DAG lifting
#print axioms TriangleLift.balanced16_supported
#print axioms TriangleLift.balanced16_to_8

-- One rectangle DAG for both bounds, including all logical completions
#print axioms TriangleLift.ComparisonDAG.blocks
#print axioms TriangleLift.reserve
#print axioms TriangleLift.split_blocks
#print axioms TriangleLift.compile_blocks
#print axioms TriangleLift.simulate_joint
#print axioms TriangleLift.balanced16_joint_supported
#print axioms TriangleLift.balanced16_joint
#print axioms TriangleLift.balanced16_triangle_joint
#print axioms TriangleLift.JointRect.forget
#print axioms TriangleLift.JointRect.toProtocol

-- Check that both input models and both output projections work together.
section
open TriangleLift Cslib.Logic.PL.StabbingPlanes
open Cslib.Communication.Lifting

variable {ι Z : Type} [Fintype ι] [DecidableEq ι] {R : (ι → Bool) → Z → Prop}

example {s h : ℕ} (T : TriangleDAG (balanced 16 R) s) (hh : T.HasDepth h) :
    RectDAG (balanced 8 R) ((4*s)^19521) :=
  (balanced16_triangle_joint T hh).forget

example (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z)
    (correct : ∀ x y, balanced 16 R x y (p.run x y)) :
    ∃ q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z,
      q.depth ≤ 19520 * p.depth ∧ ∀ x y, balanced 8 R x y (q.run x y) :=
  (balanced16_joint (ComparisonDAG.ofProtocol p le_rfl correct)).toProtocol

end

-- Real comparisons, deterministic protocols and algebraic tilings
#print axioms Lifting.Seven.seven_set_fourth_moment
#print axioms Lifting.exists_balanced16_rectangle
#print axioms Lifting.exists_balanced16_core
#print axioms Lifting.exists_balanced16_protocol
#print axioms Lifting.exists_constant_index_protocol
#print axioms Lifting.exists_protocol_of_subcube_search
#print axioms Lifting.weighted_mobius_rectangle
#print axioms Lifting.rank_sum_ge_of_no_partition
#print axioms Lifting.Spaced.exists_rank_gap
#print axioms Lifting.Spaced.exists_partition_of_bit_protocol
#print axioms Lifting.Spaced.exists_partition_of_real_protocol
#print axioms Lifting.Spaced.exists_partition_of_index16_protocol
#print axioms Lifting.exists_partition_of_real_protocol
#print axioms Cslib.Logic.PL.CNF.exists_partition_of_balanced16Search

-- Lift Nullstellensatz degree to algebraic tiling rank on four bits
#print axioms FourBit.Algebra.root
#print axioms FourBit.Algebra.algebraicRecovery
#print axioms FourBit.Algebra.weightedRank
#print axioms FourBit.Algebra.tilingLift
#print axioms FourBit.Algebra.gadgetAgreement
#print axioms FourBit.Algebra.rank_sum_ge_of_no_partition
#print axioms FourBit.Algebra.four_bit_communication
#print axioms AlgebraicCycle.gamma_lt_selector_base

-- Cycles of column pairs and the characterization of balanced gadgets
#print axioms AlgebraicCycle.cycle_recovery
#print axioms AlgebraicCycle.cycle_rank_sum
#print axioms AlgebraicCycle.cycle_protocol_bound
#print axioms AlgebraicCycle.cycle_lifting
#print axioms AlgebraicCycle.balanced_characterization
#print axioms AlgebraicCycle.balanced_cycle_iff
#print axioms AlgebraicCycle.rank_one_obstruction

-- Critical block sensitivity, End of Line and End of Potential Line
#print axioms Lifting.Lines.bit_of_cbs
#print axioms Lifting.Lines.real_of_cbs
#print axioms Lifting.Lines.Host.total
#print axioms Lifting.Lines.Host.bounded_degree
#print axioms Lifting.Lines.Host.size_lower
#print axioms Lifting.Lines.Host.size_wires
#print axioms Lifting.Lines.Host.cbs
#print axioms Lifting.Lines.Host.real_lower
#print axioms Lifting.Lines.Host.degree_one
#print axioms Lifting.Lines.Host.rank_sum_le
#print axioms Lifting.Lines.Grid.total
#print axioms Lifting.Lines.Grid.bounded_degree
#print axioms Lifting.Lines.Grid.potential
#print axioms Lifting.Lines.Grid.cbs
#print axioms Lifting.Lines.Grid.sqrt_lower
#print axioms Lifting.Lines.Grid.sqrt_upper
#print axioms Lifting.Lines.Grid.degree_le_four
#print axioms Lifting.Lines.Grid.Variant.narrow_real
#print axioms Lifting.Lines.Grid.Variant.narrow_upper
#print axioms Lifting.Lines.Grid.Variant.wide_real

-- Lift threshold degree to sign rank on four bits for partial symmetric functions
#print axioms Lifting.rank_decomposition
#print axioms Balanced.Signed.moments
#print axioms FourBit.Signed.selector_spectral
#print axioms FourBit.Signed.framePair
#print axioms FourBit.Signed.matrixRecovery
#print axioms FourBit.Signed.twoTestRank
#print axioms FourBit.Signed.parityRank
#print axioms FourBit.Signed.ninePair
#print axioms FourBit.Signed.layer_bound
#print axioms FourBit.Signed.thresholdRank
#print axioms FourBit.Signed.thresholdDegreeRank
#print axioms FourBit.Signed.thresholdDegreeRank_two

-- Four-bit positive recovery and its pointwise rank transfer
#print axioms FourBit.Positive.prof_eq_fiber
#print axioms FourBit.Positive.paper_gain_le
#print axioms FourBit.Positive.selectorGain_eq
#print axioms FourBit.Positive.gain_lt_selectorGain
#print axioms Balanced.Positive.floor_bound
#print axioms FourBit.Positive.balanced_step
#print axioms FourBit.Positive.step
#print axioms FourBit.Positive.positiveRecovery_strong
#print axioms FourBit.Positive.positiveRecovery
#print axioms FourBit.Positive.matrix_recovery_strong
#print axioms FourBit.Positive.conical_lifting_strong
#print axioms FourBit.Positive.conical_lifting

-- Conical lifting and its consequences
#print axioms Conical.Mixing.expansion
#print axioms Conical.certificate_lifting_ip16
#print axioms Conical.ip16_zero_vs_weight
#print axioms Conical.le_ecomplexity_ip16
#print axioms Conical.certificateComplexityFor_le_ecomplexityFun_ip16
#print axioms Conical.HasSplit.partition
#print axioms Conical.partition_upper
#print axioms Conical.HasSplit.pow_mul_sq_le_card_mul_of_approx_width
#print axioms Conical.xor_gap
#print axioms Conical.max3XOR_lp_lower_bound
#print axioms Conical.xor_relaxation_factor_two
#print axioms Conical.exists_xor_relaxation

-- Bounded multiplicity, including perfect completeness and the promise version
#print axioms Hierarchy.AM.disj_bounded_multiplicity
#print axioms Hierarchy.AM.disj_private_unambiguous
#print axioms UAM.Bounded.lower_bound
#print axioms UAM.Bounded.perfect_lower_bound
#print axioms UAM.Bounded.descent

-- Unambiguous AM on Disjointness, including the unique-intersection promise
#print axioms Hierarchy.AM.disj_unambiguous
#print axioms UAM.rectangle_lower_bound
#print axioms UAM.lower_bound

-- Möbius zero-tests and the structure of AM witnesses
#print axioms Hierarchy.AM.zero_test_coefficients
#print axioms Hierarchy.AM.disj_separator
#print axioms Hierarchy.AM.selected_separator
#print axioms Hierarchy.AM.disj_selected_patterns
#print axioms Hierarchy.AM.disj_witness_bound
#print axioms Hierarchy.AM.disj_witness_patterns_under_pruning
#print axioms Hierarchy.AM.Marginals.separate_moment_obstruction
#print axioms Hierarchy.AM.monotone_dnf_width
#print axioms Hierarchy.AM.ph_subset_am_iff
#print axioms Hierarchy.AM.polylog_simulation

-- Communication bounds with explicit geometric and coding inputs
#print axioms Hierarchy.AM.masked_lower
#print axioms Hierarchy.AM.disj_step
#print axioms Hierarchy.AM.disj_sharp
#print axioms Hierarchy.AM.disj_power
#print axioms Hierarchy.AM.disj_inverse
#print axioms Hierarchy.AM.field64Squares_of_evaluation
#print axioms Hierarchy.AM.goodSquares_of_field64
#print axioms Hierarchy.AM.joint_lower_bound
#print axioms Hierarchy.AM.promise_joint_lower_bound
#print axioms Hierarchy.AM.tribes_lower
#print axioms Hierarchy.AM.disj_vanishing

-- Symmetric AND lifts and probabilistic degree. Geometry p is an explicit premise.
#print axioms PHCC.price_rigidity
#print axioms PHCC.intersection_iff
#print axioms PHCC.intersection_classification
#print axioms PHCC.threshold_protocols
#print axioms PHCC.second_level_iff
#print axioms PHCC.corollary_3
#print axioms PHCC.intersection_lifting
#print axioms PHCC.quantitative_lifting

-- Quantitative separations at all fixed levels, from explicit geometric hypotheses
#print axioms Hierarchy.RectanglePrice.rank_gt
#print axioms Hierarchy.walshRigidity_of_prices
#print axioms Hierarchy.sign_approximation
#print axioms Hierarchy.ipCost_step
#print axioms Hierarchy.growth_sharp
#print axioms Hierarchy.hierarchy_of_rigidity
#print axioms Hierarchy.hierarchy_of_prices
#print axioms Hierarchy.tribes_gap
#print axioms Hierarchy.no_linear_flip
#print axioms Hierarchy.prescribed_budget
#print axioms Hierarchy.fixed_budget_separation
#print axioms Hierarchy.tribes_cover_gap
#print axioms Hierarchy.P.flip_bound
#print axioms Hierarchy.P.flip_upper
#print axioms Hierarchy.cover_iff_moments
#print axioms Hierarchy.sigma_two_iff_moments
#print axioms Hierarchy.block_moment_gap
#print axioms Hierarchy.Degeneration.ip_of_zero_protocol
#print axioms Hierarchy.Degeneration.degeneration_identity
#print axioms Hierarchy.Degeneration.rank_lower
#print axioms Hierarchy.Degeneration.rank_upper
#print axioms Hierarchy.Degeneration.power_rank_bound

-- Sum of squares, PSD rank and common semidefinite relaxations
#print axioms SoS.exists_local_gram
#print axioms SoS.GramSplit.tensor
#print axioms SoS.maskedIndex_approximation
#print axioms SoS.maskedIndex_lower_bound
#print axioms SoS.maskedIndex_approx_lower_bound
#print axioms SoS.balancedIndex_lower_bound
#print axioms SoS.balancedIndex_approx_lower_bound
#print axioms SoS.xor_sos_gap
#print axioms SoS.max3XOR_psd_lower_bound
#print axioms SoS.approx_slack
#print axioms SoS.closed_psd_rank
#print axioms SoS.IsXORSDP.factors
#print axioms SoS.max3XOR_sdp_lower_bound

-- Lift sum-of-squares degree to approximate PSD rank on four bits
#print axioms SOSLift.Walsh.sos_iff
#print axioms SOSLift.smoothing_G4
#print axioms SOSLift.selector_recovery
#print axioms SOSLift.fiber_fourier
#print axioms SOSLift.recovery_G4_fourier
#print axioms SOSLift.recovery_and_lifting_G4_linear
#print axioms SOSLift.recovery_and_lifting_G4
#print axioms SOSLift.fixed_gap_G4

-- Shared-factor recovery and simultaneous conical obstruction
#print axioms SOSLift.simultaneous_G4
#print axioms SOSLift.local_search_G4
#print axioms FourBit.Positive.Barrier.rank_one_barrier
#print axioms FourBit.Positive.Barrier.rank_two_barrier

-- Interactive quantum lifting for the four-bit selector
#print axioms Quantum.two_way_sampling
#print axioms Quantum.two_way_lifting
#print axioms Quantum.two_way_lower_bound

-- Circuit and proof complexity
#print axioms Cslib.Circuits.Monotone.exists_linear_circuit_hard_real_formula
#print axioms Cslib.Pebbling.ptcLiftedCNF_bounds
#print axioms Cslib.Pebbling.refutableInSize_ptcLiftedCNF
#print axioms Cslib.Pebbling.le_real_depth_ptcLiftedCNF
#print axioms Cslib.Pebbling.le_sp_depth_ptcLiftedCNF
#print axioms Cslib.Pebbling.le_semanticCP_depth_ptcLiftedCNF

-- The earlier deterministic theorem is imported from CSLib-frontier.
#print axioms Lifting.exists_decisionTree_logarithmic

-- Select by source module because the project keeps the original Cslib namespaces.
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Lifting).isPrefixOf mod do continue
    for decl in data.constants do
      unless decl.isTheorem || decl.isAxiom do continue
      let axioms ← collectAxioms decl.name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "{decl.name} in {mod} depends on unexpected axiom {ax}"
      checked := checked + 1
  if checked == 0 then throwError "No local theorems found"
  logInfo m!"Axiom audit passed for {checked} local theorem and axiom declarations."
