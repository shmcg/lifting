module

public import Lifting.Balanced.SOSMain
public import Lifting.FourBit.Gadget

/-! # The selector channel for matrix smoothing

Condition on Bob's column and the output. The posterior is uniform on
two rows and its centered second moment contracts by a factor of 1/2.
-/

@[expose] public section
noncomputable section
namespace SOSLift
open Finset Gadget
open scoped BigOperators

private lemma posterior_mean (u : Fin 4 → ℝ) (y : Fin 4 × Bool) :
    (∑ x, (if bit x y.1 = y.2 then (1/2 : ℝ) else 0) * u x) = channel u y := by
  rw [channel, div_eq_inv_mul (∑ x, if bit x y.1 = y.2 then u x else 0), mul_sum]
  apply sum_congr rfl
  intro x _
  split <;> simp

@[instance_reducible] def channelSystem : SmoothLift.System where
  X := Fin 4
  Y := Fin 4 × Bool
  fx := inferInstance
  fy := inferInstance
  dx := inferInstance
  dy := inferInstance
  nx := inferInstance
  ny := inferInstance
  prior _ := 1/4
  output _ := 1/8
  posterior y x := if bit x y.1 = y.2 then 1/2 else 0
  pnn _ := by norm_num
  onn _ := by norm_num
  knn _ _ := by split <;> norm_num
  ototal := by simp
  ktotal y := by simpa using (posterior_mean (fun _ => 1) y).trans (channel_const y)
  marginal u := by
    simp only [posterior_mean, ← mul_sum, Fintype.sum_prod_type, Fintype.sum_bool,
      channel_formula]
    simp [Fin.sum_univ_four]
    ring
  ρ := Real.sqrt (1/2)
  pos := by positivity
  lt := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
  contraction u := by
    simp only [posterior_mean, ← mul_sum, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2),
      Fintype.sum_prod_type, Fintype.sum_bool, channel_formula]
    have h := variance_bound u
    simp [Fin.sum_univ_four] at h ⊢
    linarith

theorem channel_mean {n r : ℕ} (A : (Fin n → Fin 4) → Matrix (Fin r) (Fin r) ℝ)
    (w : Fin n → Fin 4 × Bool) :
    (∑ x : Fin n → Fin 4, (∏ i, channelSystem.posterior (w i) (x i)) • A x) =
      𝔼 e : Fin n → Bool, A (sampleWord (fun i => (w i).1) (fun i => (w i).2) e) := by
  let b := fun i => (w i).1
  let z := fun i => (w i).2
  have hp (x : Fin n → Fin 4) : (∏ i, channelSystem.posterior (w i) (x i)) =
      if word x b = z then (1/2:ℝ)^n else 0 := by
    change (∏ i, if word x b i = z i then (1/2:ℝ) else 0) = _
    simp only [Fintype.prod_ite_zero, ← funext_iff, prod_const, card_univ, Fintype.card_fin]
  rw [Finset.expect, ← sum_fiber A b z]
  ext i j
  simp only [hp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, NNRat.smul_def, NNRat.cast_inv,
    NNRat.cast_pow, NNRat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow,
    mul_sum]
  apply sum_congr rfl
  intro x _
  split <;> simp

end SOSLift
