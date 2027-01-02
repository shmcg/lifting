import Lifting.Analytic.InfoClasses

/-! Applying rectangle recovery to all pairs of posterior labels. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped Classical BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ}

lemma one_factor {G : Gadget X Y} {γ p : ℝ} (hr : PositiveRecovery G γ p)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion γ (normp p u * normp p v) (profile G (fun x y => u x * v y))) := by
  simpa using hr n (fun x y => u x * v y) (fun _ : Unit => u) (fun _ : Unit => v)
    (fun _ => hu) (fun _ => hv) (fun _ _ => by simp)

variable {I J : Type} [Fintype I] [Fintype J] {G : Gadget X Y} {z : Word n}
variable {u : (Fin n → X) → ℝ} {v : (Fin n → Y) → ℝ}
variable (A : Label u (rowMass G z (fun x y => u x * v y)) I)
    (B : Label v (colMass G z (fun x y => u x * v y)) J)

variable [Nonempty X] [Nonempty Y] {γ p : ℝ}

include A B in
lemma finite_width (hg : 1 < γ) (hp : 1 < p) (hp2 : p ≤ 2) (hr : PositiveRecovery G γ p) :
    ∃ c, represents (profile G (fun x y => u x * v y)) c ∧
      2 * log γ * price z c ≤ internal G z (fun x y => u x * v y) +
        2 * (1 + log (Fintype.card (I × J))) * profile G (fun x y => u x * v y) z := by
  let h := profile G (fun x y => u x * v y) z
  let N : ℝ := Fintype.card (I × J)
  let a := fun q : I × J => A.val q.1 * B.val q.2
  let T := fun q : I × J => incline (a q) (A.mass q.1) (B.mass q.2)
  have hn (q : I × J) : 0 ≤ a q := mul_nonneg (A.nn _) (B.nn _)
  have hh : 0 ≤ h := profile_nn _ _ _ fun x y => by
    simpa only [a, A.onTag, B.onTag] using hn (A.tag x,B.tag y)
  have hN : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
    ⟨(A.tag (fun _ => Classical.arbitrary X), B.tag (fun _ => Classical.arbitrary Y))⟩)
  let E := fun q : I × J => Classical.choice
    (one_factor hr (A.hit q.1) (B.hit q.2) (A.hit_nn q.1) (B.hit_nn q.2))
  let : ∀ q, Fintype (E q).I := fun q => (E q).fin
  let s : (Σ q : I × J, (E q).I) → Pattern n := fun j => (E j.1).s j.2
  let b : (Σ q : I × J, (E q).I) → ℝ := fun j => a j.1 * (E j.1).c j.2
  obtain ⟨c,hc,he⟩ := compress s b fun j => mul_nonneg (hn _) ((E j.1).nn _)
  refine ⟨c,⟨hc,fun w => ?_⟩,?_⟩
  · rw [he (fun t => cube t w), Fintype.sum_sigma,rect_eq A B w]
    refine sum_congr rfl fun q _ => ?_
    change a q * (profile G (fun x y => A.hit q.1 x * B.hit q.2 y) w) = _
    rw [(E q).eq,mul_sum]
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have hq (q : I × J) : 2 * log γ * (∑ i, (width ((E q).s i) : ℝ) *
      (a q * (E q).c i * cube ((E q).s i) z)) ≤
      a q * rect A B q z * (T q + 2 * log N) + 2*h/N := by
    have h₁ := (A.mass_bound q.1).trans_eq (row_sum G z _)
    have h₂ := (B.mass_bound q.2).trans_eq (col_sum G z _)
    have hp0 := lt_trans zero_lt_one hp
    apply price_bound (E q) z hg hh hN (hn q) (A.mnn _) (B.mnn _)
      (expect_nonneg fun x _ => A.hit_nn _ x) (expect_nonneg fun y _ => B.hit_nn _ y)
      h₁ h₂ _ (rect_le A B q).1 (rect_le A B q).2
    refine mul_le_mul (ind_norm _ (A.hit_cases _) hp0 hp2) (ind_norm _ (B.hit_cases _) hp0 hp2)
      ?_ (sqrt_nonneg _)
    exact Real.rpow_nonneg (expect_nonneg fun y _ => Real.rpow_nonneg (abs_nonneg _) _) _
  have ht : price z c =
      ∑ q, ∑ i, (width ((E q).s i) : ℝ) * (a q * (E q).c i * cube ((E q).s i) z) := by
    calc
      _ = ∑ t, c t * ((width t : ℝ) * cube t z) :=
        sum_congr rfl fun t _ => by ring
      _ = _ := by
        rw [he (fun t => (width t : ℝ) * cube t z), Fintype.sum_sigma]
        refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => ?_
        exact mul_left_comm _ _ _
  rw [ht,mul_sum]
  apply (sum_le_sum fun q _ => hq q).trans_eq
  have hT : ∑ q, a q * rect A B q z * T q = internal G z (fun x y => u x * v y) := by
    rw [rect_info A B]
    exact sum_congr rfl fun q _ => mul_comm _ _
  have hS : ∑ q, a q * rect A B q z = h := (rect_eq A B z).symm
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp only [mul_add, sum_add_distrib, ← sum_mul, hS,hT]
  change _ + N * (2*h/N) = _ + (2*1 + 2*log N)*h
  rw [mul_div_cancel₀ _ hN.ne']
  ring

end Pointwise
