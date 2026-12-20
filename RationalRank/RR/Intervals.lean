import RR.Tree
import CslibFrontier.Computability.Communication.Protocol

/-!
# Monochromatic intervals for AND decision trees

Each leaf contributes the union of the queries answered yes on the path to it.
Together these unions cover every input by monochromatic intervals. We also
derive the monomial count and simulate the tree by a deterministic protocol.
-/

namespace RR

open Cslib Cslib.Communication Cslib.BitString Cslib.AndDecisionTree Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The interval from `T` to `X` is nonempty and monochromatic. -/
def MonoInterval (f : Finset ι → Bool) (T X : Finset ι) : Prop :=
  T ⊆ X ∧ ∀ Z : Finset ι, T ⊆ Z → Z ⊆ X → f Z = f X

private def evalSet (t : AndDecisionTree ι Bool) (X : Finset ι) : Bool :=
  t.eval (supportEquiv.symm X)

private theorem evalSet_node (Q : Finset ι) (l r : AndDecisionTree ι Bool) (X : Finset ι) :
    evalSet (.node Q l r) X = if Q ⊆ X then evalSet r X else evalSet l X := by
  have h : andOn Q (supportEquiv.symm X) = true ↔ Q ⊆ X := andOn_indicator_iff Q X
  simp only [evalSet, eval_node, h]

private theorem leafCover (t : AndDecisionTree ι Bool) :
    ∃ L : Finset (Finset ι), L.card ≤ 2 ^ t.depth ∧
      ∀ X : Finset ι, ∃ T ∈ L, MonoInterval (evalSet t) T X := by
  induction t with
  | leaf c =>
    exact ⟨{∅}, by simp, fun X => ⟨∅, mem_singleton_self _, empty_subset _, fun _ _ _ => rfl⟩⟩
  | node Q l r ih₀ ih₁ =>
    obtain ⟨L, hl, hL⟩ := ih₀
    obtain ⟨R, hr, hR⟩ := ih₁
    refine ⟨L ∪ R.image (Q ∪ ·), ?_, fun X => ?_⟩
    · rw [depth_node, pow_succ, Nat.mul_two]
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans ?_))
      · exact hl.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
      · exact hr.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    · by_cases hQ : Q ⊆ X
      · obtain ⟨T, hT, hsub, hm⟩ := hR X
        refine ⟨Q ∪ T, mem_union_right _ (mem_image_of_mem _ hT), union_subset hQ hsub, ?_⟩
        intro Z hZ hZX
        obtain ⟨hQZ, hTZ⟩ := union_subset_iff.mp hZ
        rw [evalSet_node, evalSet_node, ite_eq_left hQZ, ite_eq_left hQ]
        exact hm Z hTZ hZX
      · obtain ⟨T, hT, hsub, hm⟩ := hL X
        refine ⟨T, mem_union_left _ hT, hsub, ?_⟩
        intro Z hTZ hZX
        have hQZ : ¬ Q ⊆ Z := fun h => hQ (h.trans hZX)
        rw [evalSet_node, evalSet_node, ite_eq_right hQZ, ite_eq_right hQ]
        exact hm Z hTZ hZX

variable {f : Finset ι → Bool} {D : ℕ}
    (hd : complexity (fun x : ι → Bool => f (supportEquiv x)) ≤ D)

include hd in
private theorem existsTreeOnSets :
    ∃ t : AndDecisionTree ι Bool, t.depth ≤ D ∧ evalSet t = f := by
  obtain ⟨t, ht, hdepth⟩ := exists_computes_complexity (fun x : ι → Bool => f (supportEquiv x))
  refine ⟨t, hdepth.trans hd, ?_⟩
  funext X
  exact (ht (supportEquiv.symm X)).trans (congrArg f (supportEquiv.apply_symm_apply X))

include hd in
/-- At most `2 ^ D` lower endpoints suffice simultaneously for all upper endpoints. -/
theorem intervalCover :
    ∃ L : Finset (Finset ι), L.card ≤ 2 ^ D ∧
      ∀ X : Finset ι, ∃ T ∈ L, MonoInterval f T X := by
  obtain ⟨t, hdepth, he⟩ := existsTreeOnSets hd
  obtain ⟨L, hL, h⟩ := leafCover t
  rw [he] at h
  exact ⟨L, hL.trans (Nat.pow_le_pow_right (by decide) hdepth), h⟩

/-- Upper endpoints covered by a given lower endpoint. -/
noncomputable def covered (f : Finset ι → Bool) (T : Finset ι) : Finset (Finset ι) := by
  classical exact univ.filter (MonoInterval f T)

omit [DecidableEq ι] in
@[simp] theorem mem_covered {T X : Finset ι} : X ∈ covered f T ↔ MonoInterval f T X := by
  classical simp [covered]

include hd in
/-- For every distribution, some fixed lower endpoint succeeds with probability ≥ `2⁻ᴰ`. -/
theorem heavyInterval (μ : Finset ι → ℝ) (hμ : ∀ X, 0 ≤ μ X) (h1 : ∑ X, μ X = 1) :
    ∃ T, ((2 : ℝ) ^ D)⁻¹ ≤ ∑ X ∈ covered f T, μ X := by
  obtain ⟨L, hL, hc⟩ := intervalCover hd
  obtain ⟨T₀, hT₀, _⟩ := hc ∅
  have hsum : (∑ _T ∈ L, ((2 : ℝ) ^ D)⁻¹) ≤ ∑ T ∈ L, ∑ X ∈ covered f T, μ X := by
    calc
      _ = (L.card : ℝ) * ((2 : ℝ) ^ D)⁻¹ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ D * ((2 : ℝ) ^ D)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
      _ = ∑ X, μ X := by rw [h1, mul_inv_cancel₀ (by positivity)]
      _ ≤ ∑ T ∈ L, ∑ X ∈ covered f T, μ X := by
        classical
        simp only [covered, sum_filter]
        rw [sum_comm (s := L)]
        refine sum_le_sum fun X _ => ?_
        obtain ⟨T, hT, hm⟩ := hc X
        have he := single_le_sum (s := L) (f := fun U => if MonoInterval f U X then μ X else 0)
          (fun _ _ => by split <;> simp [hμ]) hT
        rwa [ite_eq_left hm] at he
  obtain ⟨T, _, hT⟩ := exists_le_of_sum_le ⟨T₀, hT₀⟩ hsum
  exact ⟨T, hT⟩

include hd in
/-- This counts the constant term too, when present. -/
theorem monomialCount :
    (monomialSupport (fun x : ι → Bool => bitVal ℝ (f (supportEquiv x)))).card ≤ 3 ^ D :=
  (card_monomialSupport_le_three_pow_complexity _).trans
    (Nat.pow_le_pow_right (by decide) hd)

/-- Alice and Bob can evaluate a conjunction on their intersection using two bits. -/
private theorem protocolForTree (t : AndDecisionTree ι Bool) :
    ∃ p : Protocol (Finset ι) (Finset ι) Bool, p.depth ≤ 2 * t.depth ∧
      ∀ X Y, p.run X Y = evalSet t (X ∩ Y) := by
  induction t with
  | leaf c => exact ⟨.output c, Nat.zero_le _, fun _ _ => rfl⟩
  | node Q l r ih₀ ih₁ =>
    obtain ⟨p, hp, hrun₀⟩ := ih₀
    obtain ⟨q, hq, hrun₁⟩ := ih₁
    let send (X : Finset ι) := decide (Q ⊆ X)
    refine ⟨.alice send p (.bob send p q), ?_, ?_⟩
    · rw [Protocol.depth_alice, Protocol.depth_bob, depth_node]
      omega
    · intro X Y
      by_cases hX : Q ⊆ X <;> by_cases hY : Q ⊆ Y <;>
        simp [send, hX, hY, evalSet_node, subset_inter_iff, hrun₀, hrun₁]

include hd in
/-- Deterministic communication complexity of the AND lift is at most `2D`. -/
theorem communication :
    Protocol.ecomplexityFun (fun X Y : Finset ι => f (X ∩ Y)) ≤ ((2 * D : ℕ) : ℕ∞) := by
  obtain ⟨t, hdepth, he⟩ := existsTreeOnSets hd
  obtain ⟨p, hp, hrun⟩ := protocolForTree t
  rw [he] at hrun
  refine (Protocol.ecomplexityFun_le_depth (p := p) (funext₂ hrun)).trans ?_
  exact_mod_cast hp.trans (Nat.mul_le_mul_left 2 hdepth)

end RR
