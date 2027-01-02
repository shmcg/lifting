import Lifting.AM.Nodes
import Lifting.Revision.CliqueLayers

/-! A signed interpolation formula for the half-integral layer. Use the
grid 1+20m(i-d) together with the extra node -1. A centered finite
difference annihilates the powers left over after dividing out the
two evaluation points 0 and -1. -/

noncomputable section
namespace OddMid.Grid
open Finset Cslib.Communication.Hierarchy.AM.Nodes
open scoped BigOperators Classical

variable {m d : ℕ}

def b (m d i : ℕ) : ℝ := 10 * m * ((i:ℝ) - d)
def t (m d i : ℕ) : ℝ := 1 + 2 * b m d i
def c (d i : ℕ) : ℝ := w (2*d) i / w (2*d) d
def a (m d i : ℕ) : ℝ := c d i / (t m d i * (t m d i+1))
def starCoeff (m d : ℕ) : ℝ := ∑ i ∈ range (2*d+1), a m d i * t m d i

lemma big (hm : 1 ≤ m) {i : ℕ} (hi : i ≠ d) :
    b m d i ≤ -10 ∨ 10 ≤ b m d i := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold b
  rcases lt_or_gt_of_ne hi with hi|hi
  · have h₁ : (i:ℝ)+1 ≤ d := by exact_mod_cast hi
    left; nlinarith
  · have h₁ : (d:ℝ)+1 ≤ i := by exact_mod_cast hi
    right; nlinarith

lemma t_ne (hm : 1 ≤ m) (d i : ℕ) : t m d i ≠ 0 ∧ t m d i + 1 ≠ 0 := by
  by_cases hi : i = d
  · subst i; norm_num [t,b]
  unfold t
  rcases big hm hi with h|h <;> constructor <;> linarith

lemma coeff_grid (m d i : ℕ) : coeff (100*m^2) d i =
    c d i / (1 - (b m d i)^2) := by
  unfold coeff c
  rw [node_cast]
  unfold b
  push_cast
  ring

lemma half (m d : ℕ) : a m d d = 1/2 := by
  have h := coeff_grid m d d
  simp only [coeff_center,b,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero,div_one] at h
  norm_num [a,t,b,← h]

lemma off (hm : 1 ≤ m) (d : ℕ) :
    ∑ i ∈ (range (2*d+1)).erase d, |a m d i| ≤ 1/(24*(m:ℝ)^2) := by
  have h := small_off_strong (show 1 ≤ m^2 by exact one_le_pow₀ hm) d
  rw [Nat.cast_pow] at h
  apply le_trans _ h
  refine sum_le_sum (fun i hi => ?_)
  rw [coeff_grid,a,abs_div,abs_div]
  have hl := big hm (mem_erase.mp hi).1
  have hn : 0 < (b m d i)^2 - 1 := by rcases hl with h|h <;> nlinarith
  rw [abs_of_neg (by linarith : 1-(b m d i)^2 < 0),neg_sub]
  refine div_le_div_of_nonneg_left (abs_nonneg _) hn ?_
  apply le_trans _ (le_abs_self _)
  unfold t
  rcases hl with h|h <;> nlinarith

lemma reflect {i : ℕ} (h : i ≤ 2*d) : c d (2*d-i) = c d i := by
  have he : ((-1:ℝ)^(2*d-i)) = (-1:ℝ)^i := by
    rcases Nat.even_or_odd i with h'|h'
    · rw [h'.neg_one_pow]
      exact (Nat.even_iff.mpr (by rw [Nat.even_iff] at h'; omega)).neg_one_pow
    · rw [h'.neg_one_pow]
      exact (Nat.odd_iff.mpr (by rw [Nat.odd_iff] at h'; omega)).neg_one_pow
  simp only [c,w,Nat.choose_symm h,he]

lemma star_eq (hm : 1 ≤ m) (d : ℕ) :
    2 * starCoeff m d = total (100*m^2) d := by
  unfold starCoeff total
  rw [two_mul]
  conv_lhs =>
    rhs
    rw [← sum_range_reflect]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ 2*d := Nat.le_of_lt_succ (mem_range.mp hi)
  have hb : b m d (2*d-i) = -b m d i := by
    unfold b
    rw [Nat.cast_sub h]; push_cast; ring
  have hc (j : ℕ) : a m d j * t m d j = c d j / (1+2*b m d j+1) := by
    have ht := t_ne hm d j
    unfold a
    rw [show 1+2*b m d j = t m d j from rfl]
    field_simp [ht.1,ht.2]
  have h₁ : 1 + 2*b m d i + 1 ≠ 0 := (t_ne hm d i).2
  have h₂ : 1 + 2*(-b m d i) + 1 ≠ 0 := by
    rw [← hb]
    exact (t_ne hm d _).2
  have h₃ : 1 - b m d i ^2 ≠ 0 := by
    by_cases hi : i = d
    · simp [hi,b]
    rcases big hm hi with h'|h' <;> nlinarith
  rw [show 2*d+1-1=2*d by omega,hc,hc,reflect h,hb,coeff_grid]
  rw [div_add_div _ _ h₁ h₂,div_eq_div_iff (mul_ne_zero h₁ h₂) h₃]
  ring

lemma star_pos (hm : 1 ≤ m) (d : ℕ) : 0 ≤ starCoeff m d := by
  have h := total_near (one_le_pow₀ hm : 1 ≤ m^2) d
  have e := (abs_le.mp h).1
  have hh : (1:ℝ) ≤ ↑(m^2 : ℕ) := by exact_mod_cast (one_le_pow₀ hm : 1 ≤ m^2)
  have hf : 1 / (12 * ↑(m^2 : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith [star_eq hm d]

lemma vanish (hm : 1 ≤ m) (d k : ℕ) (hk : k < 2*d) :
    ∑ i ∈ range (2*d+1), c d i * t m d i ^ k = 0 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  let z := (1:ℝ)/(20*m) - d
  have ht (i : ℕ) : t m d i = (20*m:ℝ) * (i + z) := by
    unfold t b z
    field_simp; ring
  calc
    _ = ((20*m:ℝ)^k / w (2*d) d) * ∑ i ∈ range (2*d+1), w (2*d) i * (i+z)^k := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [ht,mul_pow,c]
      ring
    _ = _ := by rw [finite_diff hk, mul_zero]


abbrev Ix (d : ℕ) := Option (Fin (2*d+1))
def mass (m d : ℕ) : Ix d → ℝ
  | none => starCoeff m d
  | some i => a m d i
def arg (m d : ℕ) : Ix d → ℝ
  | none => -1
  | some i => t m d i

lemma moments (hm : 1 ≤ m) (d : ℕ) (j : ℕ) (hj : j ≤ 2*d) :
    ∑ i, mass m d i * (arg m d i)^j = (∑ i, mass m d i) * (0:ℝ)^j := by
  cases j with
  | zero => simp
  | succ j =>
    induction j with
    | zero =>
      rw [Fintype.sum_option]
      simp only [mass,arg,Nat.zero_add,pow_one,mul_neg_one,mul_zero,starCoeff]
      rw [Fin.sum_univ_eq_sum_range (fun i => a m d i * t m d i)]; ring
    | succ j ih =>
      specialize ih (by omega)
      rw [zero_pow (Nat.succ_ne_zero _),mul_zero] at ih ⊢
      conv_lhs => rw [← add_zero (∑ i, mass m d i * _), ← ih, ← sum_add_distrib,Fintype.sum_option]
      simp only [mass,arg]
      rw [show starCoeff m d * (-1:ℝ)^(j+1+1) + starCoeff m d * (-1:ℝ)^(j+1) = 0 by
          rw [pow_succ _ (j+1)]; ring,zero_add]
      rw [Fin.sum_univ_eq_sum_range (fun i => a m d i * t m d i ^ (j+1+1) + a m d i * t m d i ^ (j+1)),← vanish hm d j (by omega)]
      refine sum_congr rfl fun i _ => ?_
      have ht := t_ne hm d i
      rw [a]
      field_simp [ht.1,ht.2]
      ring

lemma tv (hm : 1 ≤ m) (d : ℕ) :
    0 < ∑ i, mass m d i ∧
    (∑ i, |mass m d i|) ≤ (∑ i, mass m d i) * (1 + 1 / (m:ℝ)^2) := by
  have hstar := star_pos hm d
  have hc : d ∈ range (2*d+1) := mem_range.mpr (by omega)
  simp only [Fintype.sum_option,mass,abs_of_nonneg hstar]
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range (fun i => |a m d i|), ← add_sum_erase _ (a m d) hc,
    ← add_sum_erase _ (fun i => |a m d i|) hc,half,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have hb := off hm d
  have ha := (abs_le.mp ((abs_sum_le_sum_abs _ _).trans hb)).1
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (1:ℝ) / (24*m^2) ≤ 1/24 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith
  have hT : 1/4 ≤ starCoeff m d + (1/2 + ∑ i ∈ (range (2*d+1)).erase d, a m d i) := by
    linarith
  constructor
  · linarith
  · have h' := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ 1/(m:ℝ)^2)
    have he : (1:ℝ)/4 * (1/(m:ℝ)^2) = 6 * (1/(24*m^2)) := by ring
    linarith [show (0:ℝ) ≤ 1/(24*m^2) by positivity]

end OddMid.Grid
