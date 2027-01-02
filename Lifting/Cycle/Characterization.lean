module
public import Lifting.Cycle.Lifting
public import Lifting.Cycle.Recovery
public import Lifting.Cycle.Cheap

/-! # Balanced gadgets over any fixed field -/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open FourBit.Algebra Cslib.Communication

variable {X Y I : Type*} [Fintype X] [Fintype Y] {g : X → Y → Bool}
  [Fintype I] [Nonempty I]

theorem Cycle.weighted (C : Cycle g I) (K : Type*) [Field K] :
    Weighted g K gamma := by
  intro N J _ _ _ w hw M
  exact C.weightedRank w (fun j => (hw j).le) M

theorem Cycle.communication (C : Cycle g I) (K : Type*) [Field K] :
    CommBound g K (1 / 27) := by
  rw [show (1 / 27 : ℝ) = (1 / ((27 : ℕ) : ℝ)) by norm_num]
  exact TilingBound.communication (Weighted.tiling (C.weighted K)) gamma_gt gamma_pow

theorem transpose_weighted (C : Cycle (fun y x => g x y) I) (K : Type*) [Field K] :
    Weighted g K gamma := by
  intro N J _ _ _ w hw M
  exact transpose_weightedRank C w (fun j => (hw j).le) M

variable [Nonempty X] [Nonempty Y]

omit [Fintype X] in
/-- One explicit family simultaneously obstructs lifting over every field.
There are 2^(2*k) input coordinates. -/
theorem rank_one_obstruction (hr : ¬ 2 ≤ (signMatrix g).rank) (k : ℕ) :
    (∀ z, ∃ a, ball k z a) ∧
    (∀ (K : Type*) [Field K], hard K (ball k) (2^k)) ∧
    ∃ p : Protocol (WalshIdx k → X) (WalshIdx k → Y) (WalshMsg k × WalshMsg k),
      p.depth ≤ 4*k+2 ∧ ∀ x y, ball k (word g x y) (p.run x y) := by
  obtain ⟨a,b,hf⟩ := factor_of_not_rank hr
  exact ⟨ball_total k, fun K _ => ball_hard K k, cheap hf k⟩

omit [Fintype X] in
/-- This implication uses no balance assumption. -/
theorem LinearCommunication.rank {K : Type*} [Field K] (h : LinearCommunication g K) :
    2 ≤ (signMatrix g).rank := by
  by_contra hr
  obtain ⟨c,hc,hp⟩ := h
  obtain ⟨k,hk⟩ := growth c hc
  obtain ⟨ht,hh,p,hd,hv⟩ := rank_one_obstruction hr k
  have hle : c * (2:ℝ)^k ≤ (p.depth:ℝ) := by
    simpa using hp (ball k) ht (2^k) (hh K) p hv
  have hd' : (p.depth:ℝ) ≤ 4 * (k:ℝ) + 2 := by exact_mod_cast hd
  exact hk.not_ge (hle.trans hd')

theorem balanced_weighted (hg : Balanced g) (hr : 2 ≤ (signMatrix g).rank)
    (K : Type*) [Field K] : Weighted g K gamma := by
  intro N J _ _ _ w hw M
  exact balanced_weightedRank hg hr w (fun j => (hw j).le) M

/-- The four conditions of the balanced gadget theorem. The sign rank test
here is ordinary real matrix rank of the fixed ±1 table. Matrix entries in
the tiling and polynomial coefficients are in the arbitrary field K. -/
theorem balanced_characterization (hg : Balanced g) (K : Type*) [Field K] :
    (2 ≤ (signMatrix g).rank ↔ Weighted g K gamma) ∧
    (2 ≤ (signMatrix g).rank ↔ Exponential g K) ∧
    (2 ≤ (signMatrix g).rank ↔ LinearCommunication g K) := by
  have a : 2 ≤ (signMatrix g).rank → Weighted g K gamma :=
    fun hr => balanced_weighted hg hr K
  have b : Weighted g K gamma → Exponential g K := fun h => ⟨gamma,gamma_gt,h.tiling⟩
  have c : Exponential g K → LinearCommunication g K := fun h => h.communication
  have d : LinearCommunication g K → 2 ≤ (signMatrix g).rank := fun h => h.rank
  exact ⟨⟨a,fun h => d (c (b h))⟩,⟨fun h => b (a h),fun h => d (c h)⟩,
    ⟨fun h => c (b (a h)), d⟩⟩

theorem balanced_communication (hg : Balanced g) (hr : 2 ≤ (signMatrix g).rank)
    (K : Type*) [Field K] : CommBound g K (1 / 27) := by
  rw [show (1 / 27 : ℝ) = (1 / ((27 : ℕ) : ℝ)) by norm_num]
  exact TilingBound.communication (Weighted.tiling (balanced_weighted hg hr K)) gamma_gt gamma_pow

end AlgebraicCycle
