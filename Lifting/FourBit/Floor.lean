module

public import Lifting.FourBit.Scale
public import Lifting.FourBit.Factors
public import Lifting.FourBit.Norm

/-! # A uniform budget for the common and literal factors

Use scales in geometric progression, capped at 4/5. The penalty for each
tail value is bounded by an increment of a bounded potential, so no estimate
depends on the number or the masses of the points of the probability space.
-/
@[expose] public section
noncomputable section
namespace FourBit.Positive
open Finset

private theorem scaleRatio_pow : scaleRatio ^ (2 - p) = 2 := by
  unfold scaleRatio
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (100:ℝ) * (2-p) = 1 by
    norm_num [p], Real.rpow_one]

private def pen (t v : ℝ) := if t < v then t ^ (2 - p) * v ^ p else 0
private def pot (t v : ℝ) := min (t ^ (2 - p) * v ^ p) (2 * v ^ 2)

private theorem pen_le (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) :
    pen t v ≤ pot (scaleRatio*t) v - pot t v := by
  have hr : 0 ≤ scaleRatio := le_trans zero_le_one scaleRatio_one
  have h : 0 ≤ t ^ (2 - p) * v ^ p := by positivity
  unfold pen pot
  rw [Real.mul_rpow hr ht, scaleRatio_pow, mul_assoc]
  split
  · rename_i hl
    have hb := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ht hl.le (by norm_num [p] : 0 ≤ 2-p))
      (Real.rpow_nonneg hv p)
    rw [← Real.rpow_add (ht.trans_lt hl), sub_add_cancel, Real.rpow_two] at hb
    rw [min_eq_left (by linarith : 2 * (t ^ (2-p) * v ^ p) ≤ 2 * v^2),
        min_eq_left (by linarith : t ^ (2-p) * v ^ p ≤ 2 * v^2)]
    linarith
  · exact sub_nonneg.mpr (min_le_min (by linarith) le_rfl)

private theorem sum_pen (k : ℕ) (T v : ℝ) (hT : 0 ≤ T) (hv : 0 ≤ v) :
    ∑ j ∈ range k, pen (scaleRatio^j*T) v ≤ 2 * v^2 := by
  have hr : 0 ≤ scaleRatio := le_trans zero_le_one scaleRatio_one
  calc
    _ ≤ ∑ j ∈ range k, (pot (scaleRatio^(j+1)*T) v - pot (scaleRatio^j*T) v) := by
      refine sum_le_sum fun j _ => ?_
      rw [pow_succ', mul_assoc]
      exact pen_le _ _ (by positivity) hv
    _ ≤ 2 * v^2 := by
      rw [sum_range_sub (fun j => pot (scaleRatio^j*T) v), pow_zero, one_mul]
      exact (sub_le_self _ (le_min (by positivity) (by positivity) : 0 ≤ pot T v)).trans
        (min_le_right _ _)

private def litBound (r v z : ℝ) : ℝ :=
  if r < 4/5 ∧ r < v then 16 * r ^ (2 - p) * v ^ p else z ^ 2

private theorem size_bounds {M C : ℝ} (h : M = 11/10 ∧ C = 1.76 ∨ M = 10/11 ∧ C = 0.94) :
    4/5 ≤ M ∧ M^2 ≤ 1.21 ∧ 4/5 * (1+M^2) ≤ 2*M ∧
      M^2 + 2*(M-4/5)^2/(1-(4/5)^2) ≤ C - 0.045 ∧ M^2 ≤ C - 0.045 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num

private theorem literal_point (l f : ℝ) :
    (max l |f| + f)^2 ≤ 2*l^2 + 8*f^2 ∧
    (max l |f| - f)^2 ≤ 2*l^2 + 8*f^2 := by
  rcases max_choice l |f| with h|h
  · rw [h]
    constructor <;> nlinarith [sq_nonneg (l-f), sq_nonneg (l+f)]
  · rw [h]
    constructor <;> nlinarith [sq_abs f, sq_nonneg (|f|-f), sq_nonneg (|f|+f)]

private theorem pointwise {M C : ℝ}
    (hMC : M = 11/10 ∧ C = 1.76 ∨ M = 10/11 ∧ C = 0.94)
    (s r : ℝ) (hs : |s| ≤ 1) (hr : 0 ≤ r) :
    let f := M*s
    let l := min r (4/5)
    let H := max l |f|
    ((1-l*H)^2 + (H-l)^2)/(1-l^2) +
      (litBound r |f| (H+f) + litBound r |f| (H-f))/2 ≤
        1 + (C-0.045)*s^2 + 16 * pen r |f| := by
  obtain ⟨hm,_,ha,hc,hc'⟩ := size_bounds hMC
  have hm' : 0 < M := by linarith
  have hms : |M*s| ≤ M := by
    rw [abs_mul, abs_of_pos hm']
    exact mul_le_of_le_one_right hm'.le hs
  dsimp only
  by_cases hcap : r < 4/5
  · rw [min_eq_left hcap.le]
    have hu : (M*s)^2 ≤ (C-0.045)*s^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hc' (sq_nonneg s)
    by_cases hbig : r < |M*s|
    · rw [max_eq_right hbig.le]
      simp only [litBound, pen, hcap, hbig, and_self, ↓reduceIte]
      have he := excess_absorbed hm' hr hcap.le
        ((mul_le_mul_of_nonneg_right hcap.le (by positivity)).trans ha) hbig.le hms
      have hd := floor_cancellation hr hcap.le |M*s| (M*s)
      linarith only [hd, he, hu, sq_abs (M*s)]
    · rw [max_eq_left (le_of_not_gt hbig)]
      simp only [litBound, pen, hbig, and_false, ↓reduceIte]
      have hd := floor_cancellation hr hcap.le r (M*s)
      rw [hd, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
      linarith only [hu]
  · rw [min_eq_right (le_of_not_gt hcap)]
    simp only [litBound, hcap, false_and, ↓reduceIte]
    have hp : 0 ≤ pen r |M*s| := by unfold pen; split <;> positivity
    have hdiff : max (4/5) |M*s| - 4/5 ≤ (M-4/5)*|s| := by
      rw [sub_le_iff_le_add, max_le_iff, abs_mul, abs_of_pos hm']
      constructor
      · exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hm) (abs_nonneg _))
      · linarith
    have hd2 := pow_le_pow_left₀ (sub_nonneg.mpr (le_max_left _ _)) hdiff 2
    rw [mul_pow, sq_abs] at hd2
    rw [floor_cancellation (by norm_num : (0:ℝ) ≤ 4/5) le_rfl, mul_pow]
    have hd3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2
      (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 1 - (4/5)^2)
    conv_rhs at hd3 => rw [← mul_assoc, ← div_mul_eq_mul_div]
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg s), hd3, hp]

variable {α : Type} [Fintype α] {μ : α → ℝ}

private theorem literal_estimate (hμ : Law μ) {s Z : α → ℝ} {r M : ℝ}
    (hr : 0 ≤ r) (he : en μ s ≤ r^2) (hm : M^2 ≤ 1.21)
    (hZ : ∀ x, 0 ≤ Z x) (hbig : ∀ x, r < |M*s x| → Z x ≤ 2 * |M*s x|)
    (hp : ∀ x, Z x ^ 2 ≤ 2*(min r (4/5))^2 + 8*(M*s x)^2) :
    (lp μ Z)^2 ≤ avg μ (fun x => litBound r |M*s x| (Z x)) ∧
    (lp μ Z)^2 ≤ 16 * r^2 := by
  have hz : en μ Z ≤ 16 * r^2 := by
    calc
      _ ≤ ∑ x, μ x * (2*r^2 + 8*(M*s x)^2) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ((hp x).trans ?_) (hμ.nn x)
        have h := pow_le_pow_left₀ (le_min hr (by norm_num : (0:ℝ) ≤ 4/5))
          (min_le_left _ _) 2
        linarith
      _ = 2*r^2 + 8*M^2*en μ s := by
        unfold en avg
        conv_rhs =>
          lhs
          rw [← one_mul (2*r^2), ← hμ.mass, sum_mul]
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
      _ ≤ 16 * r^2 := by
        have h := mul_le_mul hm he (en_nonneg hμ s) (by norm_num)
        linarith [sq_nonneg r]
  have hu := (lp_sq_le hμ Z).trans hz
  refine ⟨?_,hu⟩
  by_cases hc : r < 4/5
  · simpa only [litBound, hc, true_and] using
      lp_tail hμ hr (fun x => |M*s x|) Z hZ hbig hz
  · simpa only [litBound, hc, false_and, ↓reduceIte, en] using lp_sq_le hμ Z

private theorem weighted_point (hμ : Law μ) (A B U V S E : α → ℝ) (L C : ℝ)
    (h : ∀ x, (A x ^ 2 + B x ^ 2) / L + (U x + V x) / 2 ≤ 1 + C*S x^2 + 16*E x) :
    (en μ A + en μ B)/L + (avg μ U + avg μ V)/2 ≤ 1 + C*en μ S + 16*avg μ E := by
  unfold en avg
  rw [← sum_add_distrib, ← sum_add_distrib, sum_div, sum_div, ← sum_add_distrib,
    ← hμ.mass, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  convert mul_le_mul_of_nonneg_left (h x) (hμ.nn x) using 1 <;> ring

private theorem premium {T : ℝ} (hT : 0 ≤ T) (j : Fin countScales) (u v : ℝ)
    (hu : u ≤ 16 * (scaleRatio^(j:ℕ)*T)^2)
    (hv : v ≤ 16 * (scaleRatio^(j:ℕ)*T)^2) :
    gain * (u+v) / 2 ≤ (u+v)/2 + 0.001*T^2 := by
  have hr : 0 < scaleRatio := lt_of_lt_of_le zero_lt_one scaleRatio_one
  have hh := pow_le_pow_right₀ scaleRatio_one j.isLt.le
  have hk := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hh hT) 2
  rw [gain, add_mul, one_mul, add_div]
  apply add_le_add_right
  rw [one_div, inv_mul_eq_div, div_right_comm, div_le_iff₀ (by positivity)]
  rw [mul_pow (scaleRatio^countScales)] at hk
  linarith only [hu,hv,hk]

private theorem floor_term (hμ : Law μ) (s : α → ℝ) (hs : ∀ i, |s i| ≤ 1)
    {T : ℝ} (hT : 0 ≤ T) (hE : en μ s ≤ T^2) {M C : ℝ}
    (hMC : M = 11/10 ∧ C = 1.76 ∨ M = 10/11 ∧ C = 0.94) (j : Fin countScales) :
    sideEnergy μ (fun i => M*s i) (cut T j) ≤
      1 + (C-0.045)*en μ s + 16*avg μ (fun x => pen (scaleRatio^(j:ℕ)*T) |M*s x|) +
        0.001*T^2 := by
  let r := scaleRatio^(j:ℕ)*T
  let l := cut T j
  let f (x : α) := M*s x
  let H (x : α) := max l |f x|
  let U (x : α) := H x + f x
  let V (x : α) := H x - f x
  have hTr : T ≤ r := le_mul_of_one_le_left hT (one_le_pow₀ scaleRatio_one)
  have hr := hT.trans hTr
  have he := hE.trans (pow_le_pow_left₀ hT hTr 2)
  have hm := (size_bounds hMC).2.1
  have hH (x : α) : |f x| ≤ H x := le_max_right _ _
  have htail (x : α) (h : r < |f x|) : H x = |f x| :=
    max_eq_right ((min_le_left _ _).trans h.le)
  obtain ⟨hu,hu'⟩ := literal_estimate (Z := U) hμ hr he hm
    (fun x => by dsimp [U]; linarith [(abs_le.mp (hH x)).1])
    (fun x h => by dsimp [U]; rw [htail x h]; change _ ≤ 2*|f x|; linarith [le_abs_self (f x)])
    (fun x => (literal_point l (f x)).1)
  obtain ⟨hv,hv'⟩ := literal_estimate (Z := V) hμ hr he hm
    (fun x => sub_nonneg.mpr (abs_le.mp (hH x)).2)
    (fun x h => by dsimp [V]; rw [htail x h]; change _ ≤ 2*|f x|; linarith [neg_le_abs (f x)])
    (fun x => (literal_point l (f x)).2)
  have hw := weighted_point hμ (fun x => 1-l*H x) (fun x => H x-l)
    (fun x => litBound r |f x| (U x)) (fun x => litBound r |f x| (V x))
    s (fun x => pen r |f x|) (1-l^2) (C-0.045) (fun x => pointwise hMC _ _ (hs x) hr)
  change (en μ (fun x => 1-l*H x) + en μ (fun x => H x-l))/(1-l^2) +
    gain * ((lp μ U)^2 + (lp μ V)^2)/2 ≤ _
  refine (add_le_add le_rfl (premium hT j _ _ hu' hv')).trans ?_
  rw [← add_assoc]
  exact add_le_add ((add_le_add le_rfl
    (div_le_div_of_nonneg_right (add_le_add hu hv) (by norm_num : (0:ℝ) ≤ 2))).trans hw) le_rfl

private theorem error_sum (hμ : Law μ) (s : α → ℝ) {T M : ℝ}
    (hT : 0 ≤ T) (hm : M^2 ≤ 1.21) :
    ∑ j : Fin countScales, avg μ (fun x => pen (scaleRatio^(j:ℕ)*T) |M*s x|) ≤
      2 * 1.21 * en μ s := by
  unfold avg en
  rw [sum_comm]
  unfold avg
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => pen (scaleRatio^j*T) |M*s x|)]
  refine (mul_le_mul_of_nonneg_left (sum_pen _ _ _ hT (abs_nonneg _)) (hμ.nn x)).trans ?_
  rw [sq_abs, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg (hμ.nn x) (sq_nonneg (s x)))]

/-- The scale average pays both the free terms and the charge for a fixed bit.
The two choices of scale and coefficient are for Alice and Bob, respectively. -/
theorem floor_bound (hμ : Law μ) (s : α → ℝ) (hs : ∀ i, |s i| ≤ 1)
    {T : ℝ} (hT : 0 ≤ T) (hE : en μ s ≤ T^2) {M C : ℝ}
    (hMC : M = 11/10 ∧ C = 1.76 ∨ M = 10/11 ∧ C = 0.94) :
    (∑ j : Fin countScales, sideEnergy μ (fun i => M*s i) (cut T j)) / (countScales : ℝ) ≤
      1 + C * en μ s + 0.001*T^2 := by
  have hn : (0:ℝ) < countScales := by exact_mod_cast countScales_pos
  apply (div_le_iff₀ hn).mpr
  refine (sum_le_sum fun j _ => floor_term hμ s hs hT hE hMC j).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum]
  have h := error_sum hμ s hT (size_bounds hMC).2.1
  have hk : (countScales : ℝ) = 900 := by norm_num [countScales]
  rw [hk]
  linarith only [h, en_nonneg hμ s]

end FourBit.Positive
