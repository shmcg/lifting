import Lifting.Sparse

-- Full mathematical statements and strict-degree convention.
#check Arbitrary.Sparse.analytic_recovery
#check Arbitrary.Sparse.two_sided_smoothing
#check Arbitrary.Sparse.sparse_table_iff
#check Arbitrary.Sparse.joint_recovery
#check Arbitrary.Sparse.joint_compression
#check Arbitrary.Sparse.balanced_sparse_iff

-- Proof dependencies of the ingredients and the assembled theorems.
#print axioms Arbitrary.Sparse.fiber_one
#print axioms Arbitrary.Sparse.systemX
#print axioms Arbitrary.Sparse.systemY
#print axioms Arbitrary.Sparse.profile_smooth
#print axioms Balanced.Swap.transport_kernel_fourth
#print axioms Balanced.Swap.cut_error_fourth
#print axioms SmoothLift.smoothing_fourth_uniform
#print axioms Arbitrary.Sparse.two_sided_smoothing
#print axioms Arbitrary.Sparse.pair_error
#print axioms Arbitrary.Sparse.fourier_mul_shift
#print axioms Arbitrary.Sparse.convolution_bound
#print axioms Arbitrary.Sparse.gram_roots
#print axioms Arbitrary.Sparse.budget_pair
#print axioms Arbitrary.Sparse.Budget.roots
#print axioms Arbitrary.Sparse.root_recovery
#print axioms Arbitrary.Sparse.TraceRecovery.rank
#print axioms Arbitrary.Sparse.sparsify
#print axioms Arbitrary.Sparse.shifted_cut
#print axioms Arbitrary.Sparse.sparse_of_budget
#print axioms Arbitrary.Sparse.SparseSOS.roots
#print axioms Arbitrary.Sparse.sparse_trace_recovery
#print axioms Arbitrary.Sparse.sparse_sos_recovery
#print axioms Arbitrary.Sparse.analytic_recovery
#print axioms Arbitrary.Sparse.sparse_table_iff
#print axioms Arbitrary.Sparse.balanced_sparse_iff
#print axioms Arbitrary.Sparse.selector_sparse
#print axioms Arbitrary.Sparse.five_sparse
#print axioms Arbitrary.Sparse.bounded_mixture_exact
#print axioms Arbitrary.Sparse.empirical
#print axioms Arbitrary.Sparse.joint_counts
#print axioms Arbitrary.Sparse.joint_compression
#print axioms Arbitrary.Sparse.RootRecovery.joint
#print axioms Arbitrary.Sparse.joint_recovery
