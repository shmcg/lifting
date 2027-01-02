module

public import Lifting.Balanced.PositiveNorm
public import Lifting.Balanced.PositiveStep

@[expose] public section

/-! Geometric averaging parameters and the six terms at one scale. -/
noncomputable section
namespace Balanced.Positive
open Finset Config
set_option linter.concreteInstances false
variable [cfg : Config]

def cap : ℝ := 1 - e
theorem cap_nn : 0 ≤ cap := by unfold cap; linarith [e1]
theorem cap_lt : cap < 1 := by unfold cap; linarith [e0]

def scaleRatio : ℝ := (2 : ℝ) ^ ((2 - p)⁻¹)
theorem scaleRatio_one : 1 ≤ scaleRatio :=
  Real.one_le_rpow (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr p2.le))

def cut (T : ℝ) (j : Fin countScales) : ℝ := min (scaleRatio ^ (j:ℕ) * T) cap
theorem cut_bounds {T : ℝ} (hT : 0 ≤ T) (j : Fin countScales) :
    0 ≤ cut T j ∧ cut T j ≤ cap := by
  have hr : 0 ≤ scaleRatio := le_trans zero_le_one scaleRatio_one
  unfold cut
  exact ⟨le_min (by positivity) cap_nn, min_le_right _ _⟩

def gain : ℝ := 1 + e / (16 * (scaleRatio^countScales)^2)
theorem gain_gt : 1 < gain := by
  have hr : 0 < scaleRatio := lt_of_lt_of_le zero_lt_one scaleRatio_one
  have := e0
  unfold gain
  exact lt_add_of_pos_right _ (by positivity)

variable {α : Type} [Fintype α]
def sideEnergy (μ f : α → ℝ) (l : ℝ) : ℝ :=
  let H := fun x => max l |f x|
  (en μ (fun x => 1-l*H x) + en μ (fun x => H x-l))/(1-l^2) +
    gain * ((lp μ (fun x => H x + f x))^2 + (lp μ (fun x => H x - f x))^2)/2

def freeA (l H w : ℝ) := 1 - l * H + w * (H-l)
def freeB (l D w : ℝ) := 1 - l * D - w * (D-l)
def slope (_ : ℝ) : ℝ := 1

theorem slope_pos {l : ℝ} (_ : l ≤ cap) : 0 < slope l := by norm_num [slope]
theorem free_nonneg {l H D : ℝ} (hl : 0 ≤ l) (hcap : l ≤ cap)
    (a : l ≤ H) (b : H ≤ 1) (c : l ≤ D) (hD : D ≤ 1) :
    0 ≤ freeA l H (-slope l) ∧ 0 ≤ freeB l D (-slope l) ∧
    0 ≤ freeA l H (slope l)⁻¹ ∧ 0 ≤ freeB l D (slope l)⁻¹ := by
  have := hcap.trans cap_lt.le
  simp only [freeA, freeB, slope, inv_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
theorem free_identity {l d : ℝ} (hl : 0 ≤ l) (hc : l ≤ cap) (hd : 0 < d) (H D : ℝ) :
    (freeA l H (-d) * freeB l D (-d) + d^2 * (freeA l H d⁻¹ * freeB l D d⁻¹)) /
        ((1+d^2)*(1-l^2)) = 1-H*D := by
  have ha : 0 < 1-l^2 := by nlinarith [hc.trans_lt cap_lt]
  unfold freeA freeB
  field_simp
  ring

omit cfg in
theorem literal_identity (H D f h b : ℝ) :
    ((H+f)*(D+b*h)+(H-f)*(D-b*h))/2 = H*D+b*f*h := by ring

omit cfg in
theorem literal_nonneg {H D f h : ℝ} (hf : |f| ≤ H) (hh : |h| ≤ D) (b : Bool) :
    let e := if b then (1:ℝ) else -1
    0 ≤ H+f ∧ 0 ≤ H-f ∧ 0 ≤ D+e*h ∧ 0 ≤ D-e*h := by
  rw [abs_le] at hf hh
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith

omit cfg in
theorem free_energy {d : ℝ} (hd : 0 < d) (l H : ℝ) :
    (freeA l H (-d)^2 + d^2 * freeA l H d⁻¹ ^2)/(1+d^2) =
      (1-l*H)^2+(H-l)^2 ∧
    (freeB l H (-d)^2 + d^2 * freeB l H d⁻¹ ^2)/(1+d^2) =
      (1-l*H)^2+(H-l)^2 := by
  unfold freeA freeB
  constructor <;> field_simp <;> ring

theorem floor_cancellation {l : ℝ} (hl : 0 ≤ l) (hc : l ≤ cap) (H f : ℝ) :
    ((1-l*H)^2+(H-l)^2)/(1-l^2) + ((H+f)^2+(H-f)^2)/2 =
    1 + f^2 + 2*(H-l)^2/(1-l^2) := by
  have ha : 0 < 1-l^2 := by nlinarith [hc.trans_lt cap_lt]
  field_simp
  ring

theorem excess_absorbed {M l v : ℝ} (hm : 0 < M) (hl : 0 ≤ l) (hc : l ≤ cap)
    (hM : l*(1+M^2) ≤ 2*M) (ha : l ≤ v) (hb : v ≤ M) :
    2*(v-l)^2/(1-l^2) ≤ 2*v^2 := by
  have hden : 0 < 1-l^2 := by nlinarith [hc.trans_lt cap_lt]
  have h1 : (M-l)^2 ≤ M^2*(1-l^2) := by nlinarith [mul_le_mul_of_nonneg_left hM hl]
  have h2 : (M*(v-l))^2 ≤ (v*(M-l))^2 :=
    pow_le_pow_left₀ (mul_nonneg hm.le (sub_nonneg.mpr ha)) (by nlinarith) _
  rw [div_le_iff₀ hden]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg v)]

abbrev Term := Option Bool × Bool


def weight (l : ℝ) (i : Term) : ℝ :=
  match i.1 with
  | none => (if i.2 then 1 else slope l ^ 2) / ((1 + slope l ^ 2) * (1 - l ^ 2))
  | some _ => 1/2

def factor (bob : Bool) (l : ℝ) (i : Term) (v : ℝ) : ℝ :=
  let H := max l |v|
  match i.1 with
  | none =>
    let w := if i.2 then -slope l else (slope l)⁻¹
    if bob then freeB l H w else freeA l H w
  | some b =>
    let t := if bob then sgn b * v else v
    if i.2 then H + t else H - t

theorem weight_nn {l : ℝ} (hl : 0 ≤ l) (hc : l ≤ cap) (i : Term) :
    0 ≤ weight l i := by
  have h : 0 < 1 - l ^ 2 := by nlinarith [hc.trans_lt cap_lt]
  rcases i with ⟨_|b,e⟩ <;> cases e <;> simp only [weight, ↓reduceIte, Bool.false_eq_true] <;>
    positivity

theorem factor_nn {l : ℝ} (hl : 0 ≤ l) (hc : l ≤ cap) (bob : Bool)
    (i : Term) {v : ℝ} (hv : |v| ≤ 1) :
    0 ≤ factor bob l i v := by
  have hcap := hc.trans_lt cap_lt
  have h := abs_le.mp (le_max_right l |v|)
  rcases i with ⟨_|b,e⟩
  · cases bob
    · have ha := free_nonneg hl hc (le_max_left l |v|) (max_le (by linarith) hv)
        (le_refl l) (by linarith)
      cases e
      · exact ha.2.2.1
      · exact ha.1
    · have hb := free_nonneg hl hc (le_refl l) (by linarith)
        (le_max_left l |v|) (max_le (by linarith) hv)
      cases e
      · exact hb.2.2.2
      · exact hb.2.1
  · cases bob <;> cases b <;> cases e <;> simp only [factor, Balanced.sgn, ↓reduceIte, Bool.false_eq_true] <;> linarith

theorem terms_eq {l : ℝ} (hl : 0 ≤ l) (hc : l ≤ cap) (b : Bool) (f g : ℝ) :
    (∑ i : Term, (weight l i * lit i.1 b) *
      (factor false l i f * factor true l i g)) = 1 + sgn b * f * g := by
  have ha := free_identity hl hc (slope_pos hc) (max l |f|) (max l |g|)
  have hb := literal_identity (max l |f|) (max l |g|) f g (sgn b)
  cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_option,
    factor, weight, lit, Balanced.sgn] at hb ⊢ <;>
    simp only [div_eq_mul_inv, mul_inv_rev] at ha ⊢ <;> linear_combination ha + hb

variable {μ : α → ℝ}

private theorem free_bound (hμ : Law μ) (H : α → ℝ) {l : ℝ}
    (hl : 0 ≤ l) (hc : l ≤ cap) (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ v, (F l v (-slope l)^2 + slope l ^ 2 * F l v (slope l)⁻¹ ^ 2) /
      (1 + slope l ^ 2) = (1-l*v)^2 + (v-l)^2) :
    weight l (none,true) * lp μ (fun x => F l (H x) (-slope l)) ^ 2 +
    weight l (none,false) * lp μ (fun x => F l (H x) (slope l)⁻¹) ^ 2 ≤
      (en μ (fun x => 1-l*H x) + en μ (fun x => H x-l))/(1-l^2) := by
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (lp_sq_le hμ _) (weight_nn hl hc _))
    (mul_le_mul_of_nonneg_left (lp_sq_le hμ _) (weight_nn hl hc _))).trans_eq ?_
  unfold en avg
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro x _
  simp only [weight, ↓reduceIte, Bool.false_eq_true]
  rw [← mul_add, ← hF]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

def charge (l : ℝ) (b : Bool) (i : Term) : ℝ :=
  gain ^ width1 i.1 * (weight l i * lit i.1 b)

theorem terms_bound (hμ : Law μ) (f : α → ℝ) {l : ℝ} (hl : 0 ≤ l) (hc : l ≤ cap)
    (bob b : Bool) :
    (∑ i : Term, charge l b i * lp μ (fun x => factor bob l i (f x)) ^ 2) ≤
      sideEnergy μ f l := by
  let H := fun x => max l |f x|
  have ha := free_bound hμ H hl hc freeA (fun v => (free_energy (slope_pos hc) l v).1)
  have hb := free_bound hμ H hl hc freeB (fun v => (free_energy (slope_pos hc) l v).2)
  unfold H at ha hb
  cases bob <;> cases b <;> simp [Fintype.sum_prod_type, Fintype.sum_option,
    ← sub_eq_add_neg, factor, charge, lit, width1, sideEnergy, Balanced.sgn, weight] at ha hb ⊢ <;>
    first | linarith only [ha] | linarith only [hb]


end Balanced.Positive

