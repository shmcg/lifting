import Lifting.Sampling.Lift

/-!
# Trimming a sampler with bounded total traces

Keep each PSD factor whose trace is at most a prescribed multiple of
the uniform mass, scaling it to give a density. Overlap can be lost
only on deleted rows or columns. We charge this loss to the target
marginals, which are uniform, rather than assuming any marginal bounds
on the sampler.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset
open Balanced (Word)
open Balanced.Swap (Mat)
open Gadget (unif)
open scoped BigOperators MatrixOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {n r : ℕ}

private def cut (s L : ℝ) (A : Mat (Fin r)) : Mat (Fin r) :=
  if A.trace ≤ s * L then s⁻¹ • A else 0

private lemma cut_psd {s : ℝ} (hs : 0 < s) (L : ℝ) {A : Mat (Fin r)}
    (ha : A.PosSemidef) : (cut s L A).PosSemidef := by
  unfold cut
  split
  · exact ha.smul (inv_nonneg.mpr hs.le)
  · exact Matrix.PosSemidef.zero

private lemma cut_trace {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L) (A : Mat (Fin r)) :
    (cut s L A).trace ≤ L := by
  unfold cut
  split
  · rename_i h
    rw [Matrix.trace_smul, smul_eq_mul]
    exact (inv_mul_le_iff₀ hs).mpr h
  · simpa using hL

private lemma cut_pair {s t L R : ℝ} (hs : 0 < s) (ht : 0 < t) (hL : 0 < L)
    (hR : 0 < R) {A B : Mat (Fin r)} (ha : A.PosSemidef) (hb : B.PosSemidef)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (he : (A * B).trace = q) :
    let q' := s * t * (cut s L A * cut t R B).trace
    q' ≤ q ∧ min p q ≤ min p q' + p * (A.trace / (s * L)) + p * (B.trace / (t * R)) := by
  have h1 := mul_pos hs hL
  have h2 := mul_pos ht hR
  have h3 := mul_nonneg hp (div_nonneg ha.trace_nonneg h1.le)
  have h4 := mul_nonneg hp (div_nonneg hb.trace_nonneg h2.le)
  by_cases hx : A.trace ≤ s * L
  · by_cases hy : B.trace ≤ t * R
    · have eq : s * t * (cut s L A * cut t R B).trace = q := by
        simp only [cut, hx, hy, ite_true, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, smul_eq_mul, he]
        field_simp
      dsimp only
      rw [eq]
      exact ⟨le_rfl, le_add_of_le_of_nonneg (le_add_of_nonneg_right h3) h4⟩
    · have h := le_mul_of_one_le_right hp ((one_le_div h2).mpr (le_of_not_ge hy))
      simp only [cut, hy, ite_false, mul_zero, Matrix.trace_zero, min_eq_right hp]
      exact ⟨hq, by linarith [min_le_left p q]⟩
  · have h := le_mul_of_one_le_right hp ((one_le_div h1).mpr (le_of_not_ge hx))
    simp only [cut, hx, ite_false, zero_mul, Matrix.trace_zero, mul_zero, min_eq_right hp]
    exact ⟨hq, by linarith [min_le_left p q]⟩

private lemma marginal_charge [Nonempty X] {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (P : X → Y → ℝ) (hU : ∀ x, ∑ y, P x y = unif X) (a : X → ℝ)
    (ha : (∑ x, a x) ≤ L) :
    (∑ x, ∑ y, P x y * (a x / (unif X * (K * L)))) ≤ 1 / K := by
  have hu := unif_pos X
  calc
    _ = (∑ x, a x) / (K * L) := by
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul, hU]
      field_simp
    _ ≤ L / (K * L) := div_le_div_of_nonneg_right ha (mul_pos hK hL).le
    _ = _ := by field_simp

private theorem cut_matrix [Nonempty X] [Nonempty Y]
    {P Q : X → Y → ℝ} {ε K : ℝ}
    {A : X → Mat (Fin r)} {B : Y → Mat (Fin r)}
    (hK : 0 < K) (hP : Law₂ P) (hQ : Law₂ Q) (htv : tv₂ P Q ≤ ε)
    (hU : UniformMarginals P) (hA : ∀ x, (A x).PosSemidef) (hB : ∀ y, (B y).PosSemidef)
    (he : ∀ x y, (A x * B y).trace = Q x y) (hb1 : (∑ x, (A x).trace) ≤ 1)
    (hb2 : (∑ y, (B y).trace) ≤ (r : ℝ)) :
    let Q' := fun x y => unif X * unif Y *
      (cut (unif X) K (A x) * cut (unif Y) (K * r) (B y)).trace
    (∑ x, ∑ y, Q' x y) ≤ 1 ∧ tv₂ P Q' ≤ ε + 2/K := by
  have hr : 0 < (r : ℝ) := by
    cases r with
    | zero =>
      have h := hQ.2
      simp [← he, Matrix.trace] at h
    | succ => positivity
  have hxy (x : X) (y : Y) := cut_pair (unif_pos X) (unif_pos Y) hK (mul_pos hK hr)
    (hA x) (hB y) (hP.1 x y) (hQ.1 x y) (he x y)
  constructor
  · exact le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ => (hxy x y).1) hQ.2.le
  · have h1 := marginal_charge hK zero_lt_one P hU.1 (fun x => (A x).trace) hb1
    simp only [mul_one] at h1
    have h2 := marginal_charge hK hr (fun y x => P x y) hU.2 (fun y => (B y).trace) hb2
    rw [sum_comm] at h2
    have h3 := sum_le_sum (s := univ) fun x _ =>
      sum_le_sum (s := univ) fun y _ => (hxy x y).2
    simp only [sum_add_distrib] at h3
    unfold tv₂ at htv ⊢
    rw [show 2 / K = 1 / K + 1 / K by ring]
    dsimp only
    linarith only [htv, h1, h2, h3]

/-- Trim factors, express the retained sublaw in output coordinates, and
bound its missing overlap with the pushed target. -/
theorem trim (G : Gadget X Y) [Nonempty X] [Nonempty Y]
    {P Q : (Fin n → X) → (Fin n → Y) → ℝ} {ε K : ℝ}
    {A : (Fin n → X) → Mat (Fin r)} {B : (Fin n → Y) → Mat (Fin r)}
    (hK : 0 < K) (hP : Law₂ P) (hQ : Law₂ Q) (htv : tv₂ P Q ≤ ε)
    (hU : UniformMarginals P) (hA : ∀ x, (A x).PosSemidef) (hB : ∀ y, (B y).PosSemidef)
    (he : ∀ x y, (A x * B y).trace = Q x y) (hb1 : (∑ x, (A x).trace) ≤ 1)
    (hb2 : (∑ y, (B y).trace) ≤ (r : ℝ)) :
    ∃ (A' : (Fin n → X) → Mat (Fin r)) (B' : (Fin n → Y) → Mat (Fin r)),
      (∀ x, (A' x).PosSemidef) ∧ (∀ y, (B' y).PosSemidef) ∧
      (∀ x, (A' x).trace ≤ K) ∧ (∀ y, (B' y).trace ≤ K * r) ∧
      (∑ z, base G z * profile G (fun x y => (A' x * B' y).trace) z) ≤ 1 ∧
      tv (push G P) (fun z => base G z * profile G (fun x y => (A' x * B' y).trace) z)
        ≤ ε + 2/K := by
  let A' x := cut (unif (Fin n → X)) K (A x)
  let B' y := cut (unif (Fin n → Y)) (K * r) (B y)
  let M := fun x y => (A' x * B' y).trace
  refine ⟨A', B', fun x => cut_psd (unif_pos _) _ (hA x),
    fun y => cut_psd (unif_pos _) _ (hB y), fun x => cut_trace (unif_pos _) hK.le _,
    fun y => cut_trace (unif_pos _) (by positivity) _, ?_⟩
  obtain ⟨hm, ht⟩ := cut_matrix hK hP hQ htv hU hA hB he hb1 hb2
  let Q' x y := unif (Fin n → X) * unif (Fin n → Y) * M x y
  have hsum := sum_push G Q'
  have hov := push_tv G P Q'
  unfold Q' at hsum hov
  rw [push_profile] at hsum hov
  exact ⟨hsum.le.trans hm, hov.trans ht⟩

end Arbitrary.Sampling
