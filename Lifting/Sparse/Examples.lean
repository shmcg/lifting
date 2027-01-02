import Lifting.Sparse.Recovery

/-! Concrete instances of the sparse criterion. -/
namespace Arbitrary.Sparse

/-- In sign notation this is a b (-1)^(i j). -/
def selector : Gadget (Bool × Bool) (Bool × Bool) where
  g x y := (x.1 ^^ y.1) ^^ (x.2 && y.2)
  onto := by decide

private lemma selector_regular : ∀ b, Biregular selector b := by
  unfold Biregular
  decide

private lemma selector_col : ∀ b y, ∃ z, selector.g z y = b := by decide

set_option maxHeartbeats 1500000 in
private lemma selector_rows : ∀ b x z, ∃ i s t,
    selector.g x s = b ∧ selector.g i s = b ∧
    selector.g i t = b ∧ selector.g z t = b := by decide

private lemma selector_connected (b : Bool) : Connected selector b := by
  intro u v he x y
  obtain ⟨z,hz⟩ := selector_col b y
  obtain ⟨i,s,t,hxs,his,hit,hzt⟩ := selector_rows b x z
  exact (he x s hxs).trans ((he i s his).symm.trans
    ((he i t hit).trans ((he z t hzt).symm.trans (he z y hz))))

theorem selector_graph : Combinatorial selector := by
  intro b
  refine ⟨selector_regular b,?_⟩
  exact (connected_iff_fiberConnected selector b).mp (selector_connected b)

theorem selector_sparse : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SparseTable selector C c :=
  sparse_sos_recovery selector selector_graph

theorem five_sparse : five.freq false = 2/5 ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SparseTable five C c :=
  ⟨five_bias, sparse_sos_recovery five ((good_iff_combinatorial five).mp five_good)⟩

theorem balanced_sparse_iff {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (H : Balanced.Gadget X Y) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SparseTable (ofBalanced H) C c) ↔
    2 ≤ (Matrix.of H.g).rank :=
  (sparse_table_iff (ofBalanced H)).trans (balanced_criterion H)

end Arbitrary.Sparse
