import Lifting.Balanced.Characterization

/-! XOR powers of the four-bit selector. A letter contains k address bits
and k mask bits. The Walsh transform acts on the addresses. -/
noncomputable section
namespace SelectorPower
open Finset Balanced
open scoped BigOperators

abbrev Letter (k : ℕ) := Word k × Word k
variable {k n : ℕ}

def mask (x : Word k) := ∏ i, sgn (x i)

lemma mask_sq (x : Word k) : mask x ^ 2 = 1 := by
  rw [mask, ← prod_pow]
  exact prod_eq_one fun i _ => by cases x i <;> norm_num [sgn]

lemma mask_zero (hk : 0 < k) : (𝔼 x : Word k, mask x) = 0 := by
  unfold mask
  rw [Signed.tensorMean (fun _ x => sgn x)]
  apply prod_eq_zero (mem_univ (⟨0,hk⟩ : Fin k))
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num [sgn]

def walsh (x y : Word k) : ℝ := ∏ i, sgn (x i && y i)

lemma walsh_sq (x y : Word k) : walsh x y ^ 2 = 1 := by
  rw [walsh, ← prod_pow]
  exact prod_eq_one fun i _ => by cases (x i && y i) <;> norm_num [sgn]

lemma orthogonal (y t : Word k) :
    (𝔼 x, walsh x y * walsh x t) = if y = t then 1 else 0 := by
  split
  · rename_i h
    simp only [h, ← sq, walsh_sq, Fintype.expect_const]
  · rename_i h
    simp only [walsh, ← prod_mul_distrib]
    rw [Balanced.Signed.tensorMean (fun i x => sgn (x && y i) * sgn (x && t i))]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    cases hy : y i <;> cases ht : t i <;> simp_all [sgn]


lemma walsh_energy (u : Word k → ℝ) :
    (𝔼 x, (𝔼 y, walsh x y * u y)^2) = (1/(2:ℝ)^k) * 𝔼 y, u y ^ 2 := by
  have hd (x : Word k) : (𝔼 y, walsh x y * u y)^2 =
      𝔼 y, 𝔼 t, (walsh x y * walsh x t) * (u y * u t) := by
    rw [sq,expect_mul]
    refine expect_congr rfl fun y _ => ?_
    rw [mul_expect]
    exact expect_congr rfl fun t _ => by ring
  simp_rw [hd]
  rw [expect_comm, mul_expect]
  refine expect_congr rfl fun y _ => ?_
  rw [expect_comm]
  simp only [← expect_mul, orthogonal]
  rw [Fintype.expect_eq_sum_div_card]
  simp [ite_mul, Word]
  ring


def gadget (k : ℕ) (hk : 0 < k) : Gadget (Letter k) (Letter k) where
  g x y := mask x.2 * mask y.2 * walsh x.1 y.1
  sign x y := by
    apply sq_eq_one_iff.mp
    rw [mul_pow, mul_pow, mask_sq, mask_sq, walsh_sq, one_mul, one_mul]
  row x := by
    rw [Balanced.eprod]
    simp only [← expect_mul, ← mul_expect, mask_zero hk, mul_zero, zero_mul, Fintype.expect_const]
  col y := by
    rw [Balanced.eprod]
    simp only [← expect_mul, mask_zero hk, zero_mul, Fintype.expect_const]

def out (hk : 0 < k) (x y : Fin n → Letter k) : Word n :=
  fun i => decide ((gadget k hk).g (x i) (y i) = -1)

theorem gadget_eq (hk : 0 < k) (x y : Letter k) :
    (gadget k hk).g x y = ∏ i, (sgn (x.2 i) * sgn (y.2 i) * sgn (x.1 i && y.1 i)) := by
  simp only [gadget, mask, walsh, prod_mul_distrib]

lemma norm_bound (hk : 5 ≤ k) : NormBound (gadget k (by omega)) (1/5) := by
  intro v
  let u := fun j : Word k => 𝔼 b, mask b * v (j,b)
  have he (x : Letter k) :
      (𝔼 y, (gadget k (by omega)).g x y * v y) = mask x.2 * 𝔼 j, walsh x.1 j * u j := by
    rw [Balanced.eprod, mul_expect]
    refine expect_congr rfl fun j _ => ?_
    simp only [u,gadget,mul_expect]
    exact expect_congr rfl fun b _ => by ring
  simp_rw [he,mul_pow,mask_sq,one_mul]
  rw [Balanced.eprod]
  simp only [Fintype.expect_const,walsh_energy]
  rw [Balanced.eprod (fun y => v y ^ 2)]
  have hb : 1 / (2:ℝ)^k ≤ (1/5:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    linarith
  refine mul_le_mul hb (expect_le_expect fun j _ => ?_)
    (expect_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have ha := expect_nonneg (s := (univ : Finset (Word k))) (fun b _ =>
    sq_nonneg (mask b * v (j,b) - u j))
  simp only [sub_sq, mul_pow,mask_sq,one_mul, expect_add_distrib,expect_sub_distrib,
    ← expect_mul, ← mul_expect, Fintype.expect_const] at ha
  unfold u at *
  linarith

private lemma boolean_sqrt_le_one {α : Type} [Fintype α] [Nonempty α] (u : α → ℝ)
    (hu : ∀ x, u x = 0 ∨ u x = 1) : √(𝔼 x, u x^2) ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  refine le_trans (expect_le_expect (g := fun _ => 1) ?_) (Fintype.expect_const _).le
  intro x _
  rcases hu x with h|h <;> simp [h]


theorem tail (hk : 5 ≤ k) (d : ℕ) (u v : (Fin n → Letter k) → ℝ)
    (hu : ∀ x, u x = 0 ∨ u x = 1) (hv : ∀ y, v y = 0 ∨ v y = 1) :
    let f := profile (gadget k (by omega)) (fun x y => u x * v y)
    ∀ z, |f z - ((𝔼 x, 𝔼 y, u x * v y) + ∑ s : Finset (Fin n),
      if 0 < s.card ∧ s.card < d then fourier f s * chi s z else 0)| ≤ (1 / 5 : ℝ)^d := by
  intro f z
  have hs : Spectral (gadget k (by omega)) 5 := by
    simpa only [one_div,inv_inv] using
      (spectral_iff_norm _ (show (0:ℝ) < 1/5 by norm_num)).mpr (norm_bound hk)
  have hm : weightedMass 5 f ≤ 1 :=
    (Signed.rankOne (by norm_num) hs u v).trans
      ((mul_le_mul (boolean_sqrt_le_one u hu) (boolean_sqrt_le_one v hv) (Real.sqrt_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  let c := fun s => fourier f s * chi s z
  have hc : c ∅ = 𝔼 x, 𝔼 y, u x * v y := by
    simp [c,f,Signed.fourier_profile,chi]
  have hcut : (𝔼 x, 𝔼 y, u x * v y) + (∑ s : Finset (Fin n),
      if 0 < s.card ∧ s.card < d then c s else 0) =
      ∑ s : Finset (Fin n), if s = ∅ ∨ s.card < d then c s else 0 := by
    rw [← hc, ← show (∑ s : Finset (Fin n), if s = ∅ then c s else 0) = c ∅ by simp,
        ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases he : s = ∅
    · simp [he]
    · simp [he, Finset.card_pos.mpr (ne_empty_iff_nonempty.mp he)]

  rw [hcut, ← Swap.inversion f z, ← sum_sub_distrib, div_pow, one_pow, le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ hm
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hχ : |chi s z| = 1 := by
    rw [chi,abs_prod]
    exact prod_eq_one fun i _ => by cases z i <;> norm_num [sgn]
  split
  · simp only [c,sub_self,abs_zero,mul_zero]
    positivity
  · next h =>
    rw [sub_zero,abs_mul,hχ,mul_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)


private def left (r : Bool × Bool) (x : Letter 1) := x.2 0 ^^ (x.1 0 && r.1)
private def right (r : Bool × Bool) (y : Letter 1) :=
  y.2 0 ^^ (r.2 && y.1 0) ^^ (r.1 && r.2)

private lemma predict (x y : Letter 1) :
    (𝔼 r, sgn (left r x) * sgn (right r y)) = (1/2:ℝ) * (gadget 1 (by decide)).g x y := by
  rw [gadget_eq,Fin.prod_univ_one, Balanced.eprod]
  simp only [left,right,Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  cases x.1 0 <;> cases x.2 0 <;> cases y.1 0 <;> cases y.2 0 <;> norm_num [sgn]

private def parity (S : Finset (Fin n)) (x : Word n) := decide (chi S x = -1)

private lemma sign_parity (S : Finset (Fin n)) (x : Word n) : sgn (parity S x) = chi S x := by
  have h : (chi S x)^2 = 1 := by
    rw [chi,← prod_pow]
    exact prod_eq_one fun i _ => by cases x i <;> norm_num [sgn]
  rcases sq_eq_one_iff.mp h with he|he <;> norm_num [parity,he,sgn]

theorem parity_upper (S : Finset (Fin n)) (t : Word n → Bool)
    (ht : ∀ z, sgn (t z) = chi S z) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (A B : Ω → (Fin n → Letter 1) → Bool),
    ∀ x y, (𝔼 ω, if (A ω x ^^ B ω y) = t (out (by decide) x y) then (1:ℝ) else 0) =
      (1 + (1/2:ℝ)^S.card)/2 := by
  let Ω := Fin n → Bool × Bool
  let A := fun (r : Ω) (x : Fin n → Letter 1) => parity S fun i => left (r i) (x i)
  let B := fun (r : Ω) (y : Fin n → Letter 1) => parity S fun i => right (r i) (y i)
  refine ⟨Ω,inferInstance,inferInstance,A,B,?_⟩
  intro x y
  let z := out (by decide) x y
  have he (i : Fin n) : (gadget 1 (by decide)).g (x i) (y i) = sgn (z i) := by
    rcases (gadget 1 (by decide)).sign (x i) (y i) with h|h <;> norm_num [z,out,h,sgn]

  have ha : (𝔼 r, sgn (A r x) * sgn (B r y)) = (1/2:ℝ)^S.card * sgn (t z) := by
    simp only [A,B,sign_parity,ht,chi,← prod_mul_distrib]
    let f := fun i r => if i ∈ S then sgn (left r (x i)) * sgn (right r (y i)) else 1
    have h := Signed.tensorMean f
    have h₁ (r : Ω) : (∏ i, f i (r i)) =
        ∏ i ∈ S, sgn (left (r i) (x i)) * sgn (right (r i) (y i)) := by
      simp [f]
    have h₂ (i) : (𝔼 a, f i a) = if i ∈ S then (1/2:ℝ) * sgn (z i) else 1 := by
      by_cases hi : i ∈ S <;> simp [f,hi,predict,he]
    simp_rw [h₁,h₂] at h
    simpa [← prod_filter,prod_mul_distrib] using h
  have e (a b c : Bool) : (if (a ^^ b) = c then (1:ℝ) else 0) =
      (1 + sgn a * sgn b * sgn c)/2 := by
    cases a <;> cases b <;> cases c <;> norm_num [sgn]
  simp only [e,← expect_div,expect_add_distrib,Fintype.expect_const,← expect_mul,ha]
  change (1 + (1 / 2 : ℝ) ^ S.card * sgn (t z) * sgn (t z)) / 2 = _
  cases t z <;> norm_num [sgn]

end SelectorPower
