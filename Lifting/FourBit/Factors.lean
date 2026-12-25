module

public import Lifting.FourBit.Positive
/-!
# A common free part on both fibers

The first two columns read the two signs and the last two negate them in reverse order. The two products
for the common part and two products per literal are explicit. The marginal
bounds, the cancellation of the floor and the numerical slack are separate
from the uniform Lp bound.
-/
@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset

def mean (u : Fin 4 → ℝ) := (u 0 + u 1 + u 2 + u 3) / 4
def left (u : Fin 4 → ℝ) := (u 0 + u 1 - u 2 - u 3) / 4
def right (u : Fin 4 → ℝ) := (u 0 - u 1 + u 2 - u 3) / 4
def half (x y : ℝ) := (x+y)/2
def diff (x y : ℝ) := (x-y)/2

theorem pairing (u v : Fin 4 → ℝ) (b : Bool) :
    (∑ i : Fin 4, ∑ e : Bool, u (sample i b e) * v i) / 8 =
    (mean u * half (v 0) (v 3) + (if b then 1 else -1 : ℝ) * left u * diff (v 0) (v 3)
     + (mean u * half (v 1) (v 2) + (if b then 1 else -1 : ℝ) * right u * diff (v 1) (v 2))) / 2 := by
  cases b <;> simp +decide [Fin.sum_univ_four,sample,FourBit.Positive.flip,
    mean,half,left,right,diff] <;> ring

theorem address_energy (u : Fin 4 → ℝ) :
    (left u)^2 + (right u)^2 ≤ (∑ j, (u j - mean u)^2)/4 := by
  rw [Fin.sum_univ_four]
  unfold left right mean
  nlinarith [sq_nonneg (u 0 - u 1 - u 2 + u 3)]

theorem nonneg_ratios {u : Fin 4 → ℝ} (h : ∀ i, 0 ≤ u i) :
    |left u| ≤ mean u ∧ |right u| ≤ mean u := by
  unfold left right mean
  constructor <;> rw [abs_le] <;> constructor <;> linarith [h 0,h 1,h 2,h 3]

def freeA (l H w : ℝ) := 1 - l * H + w * (H-l)
def freeB (l D w : ℝ) := 1 - l * D - w * (D-l)
def slope (l : ℝ) := (1-l*(11/10))/(11/10-l)

theorem slope_pos {l : ℝ} (hl : l ≤ 4/5) : 0 < slope l :=
  div_pos (by linarith) (by linarith)

theorem free_nonneg {l H D : ℝ} (hl : 0 ≤ l) (hcap : l ≤ 4/5)
    (a : l ≤ H) (b : H ≤ 11/10) (c : l ≤ D) (e : D ≤ 10/11) :
    0 ≤ freeA l H (-slope l) ∧ 0 ≤ freeB l D (-slope l) ∧
    0 ≤ freeA l H (slope l)⁻¹ ∧ 0 ≤ freeB l D (slope l)⁻¹ := by
  have hd := slope_pos hcap
  have h1 : 0 ≤ 1-l^2 := by nlinarith
  have h2 : 0 < 11/10-l := by linarith
  have h3 : 0 < 1-l*(11/10) := by linarith
  have h4 : 0 ≤ 1-l*H := by nlinarith
  have h5 : 0 ≤ 1-l*D := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : freeA l H (-slope l) = ((11/10-H)*(1-l^2))/(11/10-l) := by
      unfold freeA slope
      field_simp [show (11-l*10) ≠ 0 by linarith]
      ring
    rw [h]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr b) h1) h2.le
  · unfold freeB
    rw [neg_mul, sub_neg_eq_add]
    exact add_nonneg h5 (mul_nonneg hd.le (sub_nonneg.mpr c))
  · exact add_nonneg h4 (mul_nonneg (inv_pos.mpr hd).le (sub_nonneg.mpr a))
  · have h : freeB l D (slope l)⁻¹ = ((1-(11/10)*D)*(1-l^2))/(1-l*(11/10)) := by
      unfold freeB slope
      rw [inv_div]
      field_simp [show (10-l*11) ≠ 0 by linarith]
      ring
    rw [h]
    exact div_nonneg (mul_nonneg (by linarith) h1) h3.le

theorem free_identity {l d : ℝ} (hl : 0 ≤ l) (hc : l ≤ 4/5) (hd : 0 < d) (H D : ℝ) :
    (freeA l H (-d) * freeB l D (-d) + d^2 * (freeA l H d⁻¹ * freeB l D d⁻¹)) /
        ((1+d^2)*(1-l^2)) = 1-H*D := by
  have ha : 0 < 1-l^2 := by nlinarith
  unfold freeA freeB
  field_simp
  ring

theorem literal_identity (H D f h b : ℝ) :
    ((H+f)*(D+b*h)+(H-f)*(D-b*h))/2 = H*D+b*f*h := by ring

theorem literal_nonneg {H D f h : ℝ} (hf : |f| ≤ H) (hh : |h| ≤ D) (b : Bool) :
    let e := if b then (1:ℝ) else -1
    0 ≤ H+f ∧ 0 ≤ H-f ∧ 0 ≤ D+e*h ∧ 0 ≤ D-e*h := by
  rw [abs_le] at hf hh
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem free_energy {d : ℝ} (hd : 0 < d) (l H : ℝ) :
    (freeA l H (-d)^2 + d^2 * freeA l H d⁻¹ ^2)/(1+d^2) =
      (1-l*H)^2+(H-l)^2 ∧
    (freeB l H (-d)^2 + d^2 * freeB l H d⁻¹ ^2)/(1+d^2) =
      (1-l*H)^2+(H-l)^2 := by
  unfold freeA freeB
  constructor <;> field_simp <;> ring

theorem floor_cancellation {l : ℝ} (hl : 0 ≤ l) (hc : l ≤ 4/5) (H f : ℝ) :
    ((1-l*H)^2+(H-l)^2)/(1-l^2) + ((H+f)^2+(H-f)^2)/2 =
    1 + f^2 + 2*(H-l)^2/(1-l^2) := by
  have ha : 0 < 1-l^2 := by nlinarith
  field_simp
  ring

theorem excess_absorbed {M l v : ℝ} (hm : 0 < M) (hl : 0 ≤ l) (hc : l ≤ 4/5)
    (hM : l*(1+M^2) ≤ 2*M) (ha : l ≤ v) (hb : v ≤ M) :
    2*(v-l)^2/(1-l^2) ≤ 2*v^2 := by
  have hden : 0 < 1-l^2 := by nlinarith
  have h1 : (M-l)^2 ≤ M^2*(1-l^2) := by nlinarith [mul_le_mul_of_nonneg_left hM hl]
  have h2 : (M*(v-l))^2 ≤ (v*(M-l))^2 :=
    pow_le_pow_left₀ (mul_nonneg hm.le (sub_nonneg.mpr ha)) (by nlinarith) _
  rw [div_le_iff₀ hden]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg v)]

end FourBit.Positive
