import Lifting.Analytic.HCDefs
/-! Removing the prefactor by histogram decomposition and tensor powers.
The test with weight one compares a single color to a mixture of the two colors. -/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive Filter Topology
open scoped Classical BigOperators
variable {n : ℕ} {γ p C : ℝ} {X Y : Type} [Fintype X] [Fintype Y]

abbrev Kind (X : Type) (n : ℕ) := X → Fin (n+1)
def hist (x : Fin n → X) : Kind X n := fun a =>
  ⟨#{i | x i = a},Nat.lt_succ_of_le (by simpa using card_filter_le univ (fun i => x i = a))⟩
def key (x : Fin n → X) (y : Fin n → Y) := (hist x,hist y)
def hits (i : Kind X n) (x : Fin n → X) : ℝ := if hist x = i then 1 else 0
def part (D : X → Y → ℝ) (i : Kind X n × Kind Y n) :=
  test D (hits i.1) (hits i.2)

lemma part_nn {D : X → Y → ℝ} (hd : ∀ x y, 0 ≤ D x y) (i : Kind X n × Kind Y n) :
    0 ≤ part D i :=
  expect_nonneg fun x _ => expect_nonneg fun y _ => mul_nonneg
    (by unfold hits; split <;> split <;> norm_num) (prod_nonneg fun j _ => hd _ _)

def pair (D : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) :=
  𝔼 x, 𝔼 y, u x * v y * D x y

lemma pair_nn {D : X → Y → ℝ} {u : X → ℝ} {v : Y → ℝ}
    (hD : ∀ x y, 0 ≤ D x y) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    0 ≤ pair D u v :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => mul_nonneg (mul_nonneg (hu _) (hv _)) (hD _ _)

def weight (u : X → ℝ) (i : Kind X n) : ℝ := ∏ x, u x ^ (i x).val

lemma weight_nn {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (i : Kind X n) : 0 ≤ weight u i :=
  prod_nonneg fun _ _ => pow_nonneg (hu _) _

lemma weight_hist (u : X → ℝ) (x : Fin n → X) : weight u (hist x) = ∏ j, u (x j) := by
  rw [← prod_fiberwise univ x (fun i => u (x i))]
  apply prod_congr rfl
  intro y _
  rw [prod_congr (s₂ := {i | x i = y}) (g := fun _ => u y) rfl
    (fun i hi => congrArg u (mem_filter.mp hi).2),prod_const]
  rfl

lemma weight_parts (D : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) (n : ℕ) :
    (∑ i : Kind X n × Kind Y n, weight u i.1 * weight v i.2 * part D i) = (pair D u v)^n := by
  unfold part test
  simp only [mul_expect,← expect_sum_comm]
  have h (x : Fin n → X) (y : Fin n → Y) :
      (∑ i : Kind X n × Kind Y n, weight u i.1 * weight v i.2 *
        (hits i.1 x * hits i.2 y * ∏ j, D (x j) (y j))) =
      ∏ j, u (x j)*v (y j)*D (x j) (y j) := by
    rw [sum_eq_single_of_mem (key x y) (mem_univ _)]
    · simp only [key,weight_hist,hits,↓reduceIte,one_mul,prod_mul_distrib]
    · rintro ⟨i,j⟩ _ hn
      by_cases hx : hist x = i
      · have hy : hist y ≠ j := fun hy => hn (Prod.ext hx.symm hy.symm)
        simp [hits,hy]
      · simp [hits,hx]
  simp_rw [h]
  have hy (x : Fin n → X) := Balanced.Signed.tensorMean
    (fun i y => u (x i)*v y*D (x i) y)
  simp_rw [hy]
  rw [Balanced.Signed.tensorMean (fun _ x => 𝔼 y, u x*v y*D x y)]
  simp [pair]

lemma weight_rpow {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (i : Kind X n) (p : ℝ) :
    weight (fun x => u x ^ p) i = (weight u i) ^ p := by
  unfold weight
  suffices ∀ s : Finset X, (∏ x ∈ s, (u x ^ p) ^ (i x).val) = (∏ x ∈ s, u x ^ (i x).val) ^ p from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [prod_insert h,prod_insert h,ih,Real.mul_rpow (pow_nonneg (hu a) _)
      (prod_nonneg fun x _ => pow_nonneg (hu _) _), ← Real.rpow_natCast_mul (hu a),
      ← Real.rpow_mul_natCast (hu a), mul_comm p]

lemma norm_parts (hp : 0 < p) (i : Kind X n × Kind Y n) :
    normp p (hits i.1) * normp p (hits i.2) = (part (fun _ _ => 1) i) ^ (1/p) := by
  have he {U : Type} [Fintype U] (j : Kind U n) (x : Fin n → U) : |hits j x| ^ p = hits j x := by
    unfold hits
    split <;> simp [hp.ne']
  simp only [normp,he,part,test,prod_const_one,mul_one,← mul_expect,← expect_mul]
  rw [Real.mul_rpow (expect_nonneg fun x _ => by unfold hits; split <;> norm_num)
    (expect_nonneg fun y _ => by unfold hits; split <;> norm_num)]

lemma weight_norm {u : X → ℝ} {v : Y → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (hp : 0 < p) (i : Kind X n × Kind Y n) :
    weight u i.1 * weight v i.2 * (normp p (hits i.1) * normp p (hits i.2)) ≤
      (normp p u * normp p v)^n := by
  have ph := part_nn (X := X) (Y := Y) (D := fun _ _ => 1) (fun _ _ => zero_le_one) (n := n)
  have h₁ (x : X) := Real.rpow_nonneg (hu x) p
  have h₂ (y : Y) := Real.rpow_nonneg (hv y) p
  have h := single_le_sum (f := fun j : Kind X n × Kind Y n =>
      weight (fun x => u x ^ p) j.1 * weight (fun y => v y ^ p) j.2 * part (fun _ _ => 1) j)
    (fun j _ => mul_nonneg (mul_nonneg (weight_nn h₁ _) (weight_nn h₂ _)) (ph j)) (mem_univ i)
  rw [weight_parts,weight_rpow hu,weight_rpow hv, ← Real.mul_rpow (weight_nn hu _) (weight_nn hv _)] at h
  have hw := mul_nonneg (weight_nn hu i.1) (weight_nn hv i.2)
  have hh := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hw _) (ph i)) h (one_div_pos.mpr hp).le
  have a : 0 ≤ 𝔼 x, u x ^ p := expect_nonneg fun x _ => h₁ x
  have b : 0 ≤ 𝔼 y, v y ^ p := expect_nonneg fun y _ => h₂ y
  rw [Real.mul_rpow (Real.rpow_nonneg hw _) (ph i), ← Real.rpow_mul hw,mul_one_div_cancel hp.ne',
    Real.rpow_one] at hh
  rw [norm_parts hp]
  simp only [pair,mul_one,← mul_expect,← expect_mul] at hh
  rw [← Real.rpow_natCast_mul (mul_nonneg a b), mul_comm (n : ℝ),Real.rpow_mul_natCast (mul_nonneg a b),
    Real.mul_rpow a b] at hh
  simpa only [normp,abs_of_nonneg (hu _),abs_of_nonneg (hv _)] using hh

end BaseLimit
