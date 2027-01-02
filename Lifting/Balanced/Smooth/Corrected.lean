module

public import Lifting.Balanced.Smooth.CorrectedBase
public import Lifting.Balanced.Smooth.SwitchTail
public import Lifting.Balanced.Smooth.SwitchTransfer

@[expose] public section

/-! Iterating the actual matrix-valued cuts. The frame type is existentially
quantified at every step, so that row-space growth does not constrain the cut. -/

noncomputable section
namespace SmoothLift.Corrected
set_option linter.concreteInstances false
variable [sys : System]
open Matrix Finset Switch
open scoped MatrixOrder
variable {n : ℕ} {r j : Type} [Fintype r] [DecidableEq r] [Fintype j]

theorem advance (m i : ℕ) (B : ℝ) (S : W n → Matrix r r ℝ) (hs : 0 ≤ S)
    (F : W n → Matrix j r ℝ)
    (hhi : gram F ≤ U S m i)
    (hlo : U S m i - gram F ≤ Scales.δ i • U S m i)
    (htail : tail (time m i) (time m (i+1)) (Scales.P m B (i+1)) F ≤
        (Scales.δ i)^2 • U S m (i+1)) :
    ∃ V : W n → Matrix j r ℝ, gram V = U S m i ∧
      gram (cut (time m i) (time m (i+1)) (Scales.P m B (i+1)) V) ≤ U S m (i+1) ∧
      U S m (i+1) - gram (cut (time m i) (time m (i+1)) (Scales.P m B (i+1)) V) ≤
        Scales.δ (i+1) • U S m (i+1) := by
  have hsub (x : W n) : (1-Scales.δ i) • U S m i x ≤ (F x)ᴴ * F x := by
    rw [sub_smul, one_smul, sub_le_comm]
    exact hlo x
  have hδ : Scales.δ i < 1 := by linarith [(Scales.delta_bounds i).2]
  choose V he hd using fun x =>
    Polar.correct (F x) (target_pos S hs m i x) hδ (hsub x) (hhi x)
  have he' : gram V = U S m i := funext he
  have ha := (time_pos m i).le
  have hab := (time_strict m i).le
  have hb := time_pos m (i+1)
  have hm : gram (V-F) ≤ (Scales.δ i)^2 • U S m i := fun x => hd x
  have h := Kmat_mono ha hab hb hm
  rw [Kmat_smul, evolves] at h
  let L := Scales.P m B (i+1)
  have hRF : tail (time m i) (time m (i+1)) L (V-F) ≤
      (Scales.δ i)^2 • U S m (i+1) := by
    intro x
    apply le_trans _ (h x)
    exact sub_le_self _ (posSemidef_conjTranspose_mul_self _).nonneg
  have hsum := (tail_add ha hab hb (V-F) F (L := L)).trans
    (add_le_add (add_le_add hRF hRF) (add_le_add htail htail))
  rw [sub_add_cancel] at hsum
  have heq : tail (time m i) (time m (i+1)) L V =
      U S m (i+1) - gram (cut (time m i) (time m (i+1)) L V) := by
    unfold tail
    rw [he', evolves]
    rfl
  refine ⟨V, he', sub_nonneg.mp ?_, ?_⟩
  · rw [← heq]
    exact tail_nonneg ha hab hb _ _
  · rw [← heq, Scales.delta_next]
    refine hsum.trans_eq ?_
    module

omit [Fintype r] in
private lemma pay {m i : ℕ} {B : ℝ} (hB : 2048 ≤ B) (hi : i ≤ m)
    (S : W n → Matrix r r ℝ) (hs : 0 ≤ S) :
    Real.exp (-Iteration.exponent m B i) • U S m (i+1) ≤
       (Scales.δ i)^2 • U S m (i+1) := by
  intro x
  simp only [Pi.smul_apply]
  rw [Matrix.le_iff, ← sub_smul]
  exact (target_pos S hs m _ _).posSemidef.smul (sub_nonneg.mpr (Iteration.δ_pays hi hB))

omit sys in
private lemma Pnn (m i : ℕ) {B : ℝ} (hB : 2048 ≤ B) (hi : i ≤ m+1) :
    0 ≤ Scales.P m B i := by
  have h : 0 ≤ B := by linarith
  have hk := Scales.kpos m i
  exact le_trans (by positivity) (Scales.P_bounds m i hi h).1

private lemma seed (m : ℕ) {B : ℝ} (hB : 2048 ≤ B)
    (S : W n → Matrix r r ℝ) (hs : 0 ≤ S)
    (F : W n → Matrix j r ℝ)
    (hhi : gram F ≤ S)
    (hlo : S - gram F ≤ (1/64 : ℝ) • S + (1/2 : ℝ)^(2^m / 4096 : ℕ) • (1 : W n → Matrix r r ℝ))
    (hfirst : tail (1/2) (1/2+Scales.k m 1) (Scales.P m B 1) F ≤
      Real.exp (-Iteration.exponent m B 0) • Kmat (1/2) (1/2+Scales.k m 1) S) :
    ∃ G : W n → Matrix (j ⊕ r) r ℝ, gram G ≤ U S m 0 ∧
      U S m 0 - gram G ≤ Scales.δ 0 • U S m 0 ∧
      tail (time m 0) (time m 1) (Scales.P m B 1) G ≤
        (Scales.δ 0)^2 • U S m 1 := by
  let D := Real.sqrt (η m) • (1 : Matrix r r ℝ)
  let G := stack F (fun _ => D)
  have hG : gram G = gram F + η m • (1 : W n → Matrix r r ℝ) := by
    funext x
    exact Polar.gram_pad (F x) (η_pos m).le
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [initial, hG]
    exact add_le_add_left hhi _
  · rw [initial, hG, add_sub_add_right_eq_sub, Scales.delta_zero]
    refine hlo.trans ?_
    have he : (1/64 : ℝ) • S + (1/2 : ℝ)^(2^m / 4096 : ℕ) • (1 : W n → Matrix r r ℝ)
        = (1/64 : ℝ) • (S + η m • (1 : W n → Matrix r r ℝ)) := by
      rw [smul_add, smul_smul, η, ← mul_assoc]
      norm_num
    rw [he, ← initial]
    intro x
    simp only [Pi.smul_apply]
    rw [Matrix.le_iff, ← sub_smul]
    exact (target_pos S hs _ _ _).posSemidef.smul (by norm_num)
  · apply le_trans _ (pay hB (Nat.zero_le m) S hs)
    unfold G
    rw [tail_stack, tail_constant (time_pos m 0).le (time_strict m 0).le
      (time_pos m 1) (Pnn m 1 hB (by omega)), add_zero, U,
      show time m 1 = 1/2 + Scales.k m 1 by rw [time_succ, time_zero], time_zero,
      smul_add]
    refine hfirst.trans (le_add_of_nonneg_right ?_)
    rw [smul_smul]
    intro x
    exact (PosSemidef.one.smul (mul_nonneg (Real.exp_pos _).le (η_pos m).le)).nonneg

/-- Conditional transfer at the next step with both cutoff estimates discharged. -/
lemma next_tail (m i : ℕ) (hi : i < m) {B : ℝ} (hB : 2048 ≤ B)
    (S : W n → Matrix r r ℝ) (hs : 0 ≤ S)
    (V : W n → Matrix j r ℝ) (he : gram V = U S m i) :
    tail (time m (i+1)) (time m (i+2)) (Scales.P m B (i+2))
      (cut (time m i) (time m (i+1)) (Scales.P m B (i+1)) V) ≤
      (Scales.δ (i+1))^2 • U S m (i+2) := by
  refine le_trans ?_ (pay hB (show i+1 ≤ m from hi) S hs)
  have hab : time m (i+1) - time m i = Scales.k m (i+1) := by
    rw [time_succ, add_sub_cancel_left]
  have hbc : time m (i+2) - time m (i+1) = Scales.k m (i+2) := by
    rw [time_succ m (i+1), add_sub_cancel_left]
  have hsched : Scales.P m B (i+2) =
      (1 + 8 * Scales.e m (i+1)) * (Scales.k m (i+2) * (1 / Scales.k m (i+1) + 4)) *
        Scales.P m B (i+1) := Scales.cut_step _ _ _ _ (Scales.kpos m (i+1))
  intro x
  have hstep := Switch.transfer
    (show 1/4 ≤ time m i by linarith [time_lo m i])
    (time_strict m i) (time_strict m (i+1)) (Scales.kpos m (i+1)) hab.symm.le
    (congrArg (fun t => t * (1 / Scales.k m (i+1) + 4)) hbc.symm)
    (Scales.epos m (i+1)) (Scales.e_bound m (i+1) hi)
    (Pnn m (i+1) hB (by omega)) le_rfl hsched.ge V x
  rw [he, evolves, evolves, neg_mul, neg_mul] at hstep
  exact hstep

/-- Correct the initial relative approximation for m+1 steps and expose the
exact input of the last cut for the terminal degree estimate. -/
theorem finish (m : ℕ) {B : ℝ} (hB : 2048 ≤ B)
    (S : W n → Matrix r r ℝ) (hs : 0 ≤ S)
    (F : W n → Matrix j r ℝ)
    (hhi : gram F ≤ S)
    (hlo : S - gram F ≤ (1/64 : ℝ) • S + (1/2 : ℝ)^(2^m / 4096 : ℕ) • (1 : W n → Matrix r r ℝ))
    (hfirst : tail (1/2) (1/2+Scales.k m 1) (Scales.P m B 1) F ≤
      Real.exp (-Iteration.exponent m B 0) • Kmat (1/2) (1/2+Scales.k m 1) S) :
    ∃ (J : Type) (_ : Fintype J) (V : W n → Matrix J r ℝ),
      gram V = U S m m ∧
      gram (cut (time m m) (time m (m+1)) (Scales.P m B (m+1)) V) ≤ U S m (m+1) ∧
      U S m (m+1) - gram (cut (time m m) (time m (m+1)) (Scales.P m B (m+1)) V) ≤
        Scales.δ (m+1) • U S m (m+1) := by
  have aux (i : ℕ) (hi : i ≤ m) :
      ∃ (J : Type) (_ : Fintype J) (V : W n → Matrix J r ℝ),
        gram V = U S m i ∧
        gram (cut (time m i) (time m (i+1)) (Scales.P m B (i+1)) V) ≤ U S m (i+1) ∧
        U S m (i+1) - gram (cut (time m i) (time m (i+1)) (Scales.P m B (i+1)) V) ≤
          Scales.δ (i+1) • U S m (i+1) := by
    induction i with
    | zero =>
      obtain ⟨G, hu, hl, ht⟩ := seed m hB S hs F hhi hlo hfirst
      exact ⟨j ⊕ r, inferInstance, advance m 0 B S hs G hu hl ht⟩
    | succ i ih =>
      obtain ⟨J, inst, V, hv, hu, hl⟩ := ih (Nat.le_of_succ_le hi)
      let : Fintype J := inst
      exact ⟨R n × J, inferInstance, advance m (i+1) B S hs _ hu hl
        (next_tail m i hi hB S hs V hv)⟩
  exact aux m le_rfl

end SmoothLift.Corrected
