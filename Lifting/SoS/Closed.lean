/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module

public import Lifting.SoS.Normalize

/-!
# Closedness of bounded PSD rank

Normalize all approximate factorizations into a common compact set. The image
under the trace pairing is compact, so imposing arbitrarily small entrywise
errors yields an exact factorization of the same dimension.
-/

public section

namespace Cslib.Communication.SoS

open Matrix Finset

variable {X Y R : Type}

private def factorBox (R : Type) (M : ℝ) : Set (Matrix R R ℝ) :=
  (Set.Icc (-M) M).matrix ∩ {P | P.PosSemidef}

private theorem factorBox_compact (R : Type) (M : ℝ) : IsCompact (factorBox R M) :=
  isCompact_Icc.matrix.inter_right isClosed_setOfPred_posSemidef

variable [Fintype R] [DecidableEq R]

private theorem mem_factorBox {P : Matrix R R ℝ} (hp : P.PosSemidef)
    {M : ℝ} (hm : P.trace ≤ M) : P ∈ factorBox R M := by
  refine ⟨Set.mem_matrix.mpr fun i j => abs_le.mp (le_trans ?_ hm), hp⟩
  rw [← abs_of_nonneg hp.trace_nonneg, ← sq_le_sq]
  calc
    (P i j) ^ 2 ≤ ∑ l, (P i l) ^ 2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)
    _ ≤ ∑ k, ∑ l, (P k l) ^ 2 :=
      single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
    _ ≤ P.trace ^ 2 := sum_sq_le_trace_sq hp

/-- If a compact set contains arbitrarily accurate approximations to a matrix,
then it contains that matrix. -/
private theorem compact_approx {K : Set (X → Y → ℝ)} (hc : IsCompact K)
    (H : X → Y → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ G ∈ K, ∀ x y, |G x y - H x y| ≤ ε) : H ∈ K := by
  let T (ε : Set.Ioi (0 : ℝ)) := K ∩ ⋂ x, ⋂ y, {G : X → Y → ℝ | |G x y - H x y| ≤ ε.val}
  have hdir : Directed (· ⊇ ·) T := by
    intro a b
    have hmono (i j : Set.Ioi (0 : ℝ)) (hij : i ≤ j) : T i ⊆ T j := by
      rintro G ⟨hG, ht⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at ht
      exact ⟨hG, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun y => (ht x y).trans hij⟩
    exact ⟨min a b, hmono _ _ (min_le_left _ _), hmono _ _ (min_le_right _ _)⟩
  have hne (ε : Set.Ioi (0 : ℝ)) : (T ε).Nonempty := by
    obtain ⟨G, hG, hε⟩ := h ε.val ε.property
    exact ⟨G, hG, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr (hε x)⟩
  have hcompact (ε : Set.Ioi (0 : ℝ)) : IsCompact (T ε) := by
    apply hc.inter_right
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le (by fun_prop) continuous_const
  let one : Set.Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨one⟩
  obtain ⟨G, hG⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hdir hne hcompact (fun ε => (hcompact ε).isClosed)
  have hGK : G ∈ K := (Set.mem_iInter.mp hG one).1
  have heq : G = H := by
    funext x y
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)
    rw [zero_add]
    exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hG ⟨ε, hε⟩).2 x) y
  rwa [← heq]

/-- Uniformly bounded PSD rank is preserved under entrywise limits of finite matrices. -/
theorem closed_psd_rank [Fintype X] [Fintype Y] (H : X → Y → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (P : X → Matrix R R ℝ) (Q : Y → Matrix R R ℝ),
      (∀ x, (P x).PosSemidef) ∧ (∀ y, (Q y).PosSemidef) ∧
      (∀ x y, |(P x * Q y).trace - H x y| ≤ ε)) :
    ∃ (P : X → Matrix R R ℝ) (Q : Y → Matrix R R ℝ),
      (∀ x, (P x).PosSemidef) ∧ (∀ y, (Q y).PosSemidef) ∧
      (∀ x y, (P x * Q y).trace = H x y) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun z : X × Y => H z.1 z.2).bddAbove
  let M := max B 0 + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  let U := Set.univ.pi fun _ : X => factorBox R M
  let V := Set.univ.pi fun _ : Y => factorBox R (Fintype.card R)
  let pair (p : (X → Matrix R R ℝ) × (Y → Matrix R R ℝ)) (x : X) (y : Y) :=
    (p.1 x * p.2 y).trace
  have hp : Continuous pair := by
    exact continuous_pi fun x => continuous_pi fun y =>
      (((continuous_apply x).comp continuous_fst).matrix_mul
        ((continuous_apply y).comp continuous_snd)).matrix_trace
  have hu : IsCompact U := isCompact_univ_pi fun _ => factorBox_compact _ _
  have hv : IsCompact V := isCompact_univ_pi fun _ => factorBox_compact _ _
  suffices hmem : H ∈ pair '' (U ×ˢ V) by
    obtain ⟨⟨P,Q⟩, ⟨hp, hq⟩, heq⟩ := hmem
    exact ⟨P, Q, fun x => (Set.mem_univ_pi.mp hp x).2, fun y => (Set.mem_univ_pi.mp hq y).2,
      fun x y => congrFun (congrFun heq x) y⟩
  apply compact_approx ((hu.prod hv).image hp)
  intro ε hε
  obtain ⟨P, Q, hP, hQ, herr⟩ := h (min ε 1) (lt_min hε zero_lt_one)
  have hbound (x : X) (y : Y) : (P x * Q y).trace ≤ M := by
    have hxy : H x y ≤ B := hB (Set.mem_range_self (x, y))
    exact (sub_le_iff_le_add.mp ((abs_le.mp (herr x y)).2.trans (min_le_right _ _))).trans
      (by simpa only [M, add_comm] using add_le_add_left (hxy.trans (le_max_left B 0)) 1)
  obtain ⟨P', Q', hp', hq', heq, hup, huq⟩ := normalize_trace P Q M hm hP hQ hbound
  refine ⟨pair (P', Q'), ⟨(P', Q'), ⟨Set.mem_univ_pi.mpr fun x => mem_factorBox (hp' x) (hup x),
    Set.mem_univ_pi.mpr fun y => mem_factorBox (hq' y) (huq y)⟩, rfl⟩, ?_⟩
  intro x y
  change |(P' x * Q' y).trace - H x y| ≤ ε
  rw [heq x y]
  exact (herr x y).trans (min_le_left _ _)

end Cslib.Communication.SoS
