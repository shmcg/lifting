import Lifting.Sampling.Law
import Lifting.Arbitrary.NecLaw
import Lifting.Sparse.Shift

/-!
# A dual basis for the product law of a gadget

The two functions dual to the constant and the centered sign are the
constant and the sign divided by twice its probability. Taking products
gives a change of basis triangular in the inclusion order on masks.
-/
noncomputable section
namespace Arbitrary.Sampling.Bias
open Finset
open scoped BigOperators
open Balanced (Word chi sgn fourier)
open Balanced.Swap (Masks inversion DegreeLT)
open Arbitrary.Sparse (RootSupport)

variable {X Y : Type} [Fintype X] [Fintype Y] {n d m : ℕ} (G : Gadget X Y)

lemma freq_total : G.freq true + G.freq false = 1 := by
  obtain ⟨x,y,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  exact Nec.freq_sum G true

lemma total : (∑ z : Word n, base G z) = 1 := by
  unfold base
  rw [← Fintype.prod_sum (fun _ : Fin n => G.freq)]
  simp only [Fintype.sum_bool, freq_total, prod_const_one]

def dual (b : Bool) : ℝ := sgn b / (2 * G.freq b)

def centered (b : Bool) : ℝ := 2 * sgn b * G.freq (!b)

def basis (s : Masks n) (z : Word n) : ℝ := ∏ i ∈ s, centered G (z i)

def test (s : Masks n) (z : Word n) : ℝ := ∏ i ∈ s, dual G (z i)

def coeff (p : Word n → ℝ) (s : Masks n) : ℝ :=
  ∑ z, base G z * p z * test G s z

lemma dual_eq (a b : Bool) :
    G.freq b * (dual G b * centered G a + 1) = if b = a then 1 else 0 := by
  have h := (G.freq_pos b).ne'
  unfold dual centered
  have hh : G.freq b * (sgn b / (2 * G.freq b)) = sgn b / 2 := by field_simp
  rw [mul_add, ← mul_assoc, hh]
  cases a <;> cases b <;> norm_num [sgn] <;> linarith [freq_total G]

lemma delta (z x : Word n) :
    base G z * (∑ s, test G s z * basis G s x) = if z = x then 1 else 0 := by
  let f := fun i => dual G (z i) * centered G (x i)
  have hs : (∑ s, test G s z * basis G s x) = ∏ i, (f i + 1) := by
    simpa only [test, basis, ← prod_mul_distrib, prod_const_one, mul_one] using
      (Fintype.prod_add f (fun _ => 1)).symm
  rw [base, hs, ← prod_mul_distrib]
  simp only [f,dual_eq]
  split
  · subst x; simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma recover (p : Word n → ℝ) (x : Word n) :
    (∑ s, coeff G p s * basis G s x) = p x := by
  simp only [coeff, sum_mul]
  rw [sum_comm]
  have h (z : Word n) :
      (∑ s, base G z * p z * test G s z * basis G s x) =
        p z * (base G z * (∑ s, test G s z * basis G s x)) := by
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [h, delta]
  simp

lemma lower (s t : Masks n) (h : ¬ s ⊆ t) : coeff G (chi t) s = 0 := by
  let u (i : Fin n) (b : Bool) := if i ∈ s then dual G b else 1
  let v (i : Fin n) (b : Bool) := if i ∈ t then sgn b else 1
  have hu (z : Word n) : test G s z = ∏ i, u i (z i) := by
    simp [test, u, prod_ite_mem]
  have hv (z : Word n) : chi t z = ∏ i, v i (z i) := by
    simp [chi, v, prod_ite_mem]
  simp only [coeff, hu, hv, base, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => G.freq b * v i b * u i b)]
  obtain ⟨i,hi,hj⟩ := not_subset.mp h
  apply prod_eq_zero (mem_univ i)
  rw [Fintype.sum_bool]
  have h₀ := (G.freq_pos false).ne'
  have h₁ := (G.freq_pos true).ne'
  norm_num [u,v,hi,hj,dual,sgn]
  field_simp
  ring

lemma coeff_zero {p : Word n → ℝ} {s : Masks n}
    (h : ∀ t, s ⊆ t → fourier p t = 0) : coeff G p s = 0 := by
  have he : coeff G p s = ∑ t, fourier p t * coeff G (chi t) s := by
    conv_lhs => rw [← funext (inversion p)]
    simp only [coeff, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  refine sum_eq_zero fun t _ => ?_
  by_cases ht : s ⊆ t
  · rw [h t ht, zero_mul]
  · rw [lower G s t ht, mul_zero]

lemma basis_norm (s : Masks n) :
    (∑ t, |fourier (basis G s) t|) ≤ 2^s.card := by
  let u (i : Fin n) (b : Bool) := if i ∈ s then centered G b else 1
  let v (t : Masks n) (i : Fin n) (b : Bool) := if i ∈ t then sgn b else 1
  have hu (z : Word n) : basis G s z = ∏ i, u i (z i) := by
    simp [basis, u, prod_ite_mem]
  have hv (t : Masks n) (z : Word n) : chi t z = ∏ i, v t i (z i) := by
    simp [chi, v, prod_ite_mem]
  have he (t : Masks n) :
      fourier (basis G s) t = ∏ i, 𝔼 b, u i b * v t i b := by
    simp only [fourier, hu, hv, ← prod_mul_distrib]
    exact Balanced.Signed.tensorMean (fun i b => u i b * v t i b)
  calc
    _ = ∑ t ∈ s.powerset, |fourier (basis G s) t| := by
      symm
      refine sum_subset (subset_univ _) fun t _ ht => ?_
      obtain ⟨i,hi,hj⟩ := not_subset.mp (mt mem_powerset.mpr ht)
      rw [abs_eq_zero, he]
      apply prod_eq_zero (mem_univ i)
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      norm_num [u,v,hi,hj,sgn]
    _ ≤ ∑ _ ∈ s.powerset, (1 : ℝ) := by
      refine sum_le_sum fun t _ => ?_
      rw [he, abs_prod]
      apply prod_le_one₀ (fun _ _ => abs_nonneg _)
      intro i _
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, abs_le]
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
        norm_num [u,v,hs,ht,centered,sgn] <;>
        constructor <;> linarith [freq_total G, G.freq_pos true, G.freq_pos false]
    _ = _ := by simp [card_powerset]

lemma coeff_norm {K : ℝ} (hK : ∀ b, |dual G b| ≤ K) (p : Word n → ℝ) (s : Masks n) :
    |coeff G p s| ≤ (∑ z, base G z * |p z|) * K^s.card := by
  unfold coeff
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  have hb : 0 ≤ base G z := prod_nonneg fun _ _ => (G.freq_pos _).le
  rw [abs_mul, abs_mul,abs_of_nonneg hb]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb (abs_nonneg _))
  rw [test,abs_prod, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hK _

lemma coeff_support {p : Word n → ℝ} (hp : DegreeLT (d+1) p) (hs : RootSupport m p) :
    ∃ V : Finset (Masks n), V.card ≤ m * 2^d ∧ (∀ s ∈ V, s.card ≤ d) ∧
      ∀ s, s ∉ V → coeff G p s = 0 := by
  obtain ⟨U,hc,hu⟩ := hs
  let W := U.filter fun t => t.card ≤ d
  refine ⟨W.biUnion Finset.powerset, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ t ∈ W, t.powerset.card := card_biUnion_le
      _ ≤ ∑ _ ∈ W, 2^d := sum_le_sum fun t ht => by
        rw [card_powerset]
        exact pow_le_pow_right₀ (by decide) (mem_filter.mp ht).2
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hc)
  · intro s hs
    obtain ⟨t,ht,h⟩ := mem_biUnion.mp hs
    exact (card_le_card (mem_powerset.mp h)).trans (mem_filter.mp ht).2
  · intro s hs
    apply coeff_zero
    intro t ht
    by_cases hdt : t.card ≤ d
    · exact hu t fun h => hs (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨h,hdt⟩, mem_powerset.mpr ht⟩)
    · exact high_zero hp t (by omega)

end Arbitrary.Sampling.Bias
