import Lifting.Sparse.Joint

/-! Base-two costs and explicit bounds on the rounding in joint compression. -/
noncomputable section
namespace Arbitrary.Sampling
open Arbitrary.Sparse

def lg (x : ℝ) : ℝ := Real.log x / Real.log 2

lemma logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma lg_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) logTwoPos.le

lemma lg_le_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg x ≤ lg y ↔ x ≤ y := by
  rw [lg,lg,div_le_div_iff_of_pos_right logTwoPos, Real.log_le_log_iff hx hy]

lemma lg_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  rw [lg,lg,lg,Real.log_mul hx.ne' hy.ne',add_div]

lemma lg_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x/y) = lg x - lg y := by
  rw [lg,lg,lg,Real.log_div hx.ne' hy.ne',sub_div]

lemma lg_pow {x : ℝ} (_hx : 0 < x) (d : ℕ) : lg (x^d) = d * lg x := by
  rw [lg,lg,Real.log_pow,mul_div_assoc]

lemma lg_two : lg 2 = 1 := div_self logTwoPos.ne'
lemma lg_one : lg 1 = 0 := by simp [lg]
lemma lg_nonneg {x : ℝ} (h : 1 ≤ x) : 0 ≤ lg x :=
  div_nonneg (Real.log_nonneg h) logTwoPos.le
lemma lg_exp (x : ℝ) : lg (Real.exp x) = x / Real.log 2 := by
  rw [lg,Real.log_exp]
lemma lg_slack {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) : 1 ≤ lg (2/η) := by
  rw [← lg_two]
  exact lg_mono (by norm_num) ((le_div_iff₀ hη).mpr (by linarith))

lemma lg_joint {B T δ : ℝ} (hT : 1 ≤ T) (hb : B ≤ T) (hd : 0 < δ) (hd' : δ ≤ 1) :
    lg ((jointSize B δ + 1 : ℕ) : ℝ) ≤ 7 + 3 * (lg T - lg δ) := by
  let a := max 1 ⌈2*B/δ⌉₊
  have ha : 1 ≤ (a:ℝ) := by exact_mod_cast (show 1 ≤ a from le_max_left _ _)
  have ht : 1 ≤ T/δ := (le_div_iff₀ hd).mpr (by linarith)
  have hT' : 0 < T := by linarith
  have hx : (a:ℝ) ≤ (2:ℝ)^2 * (T/δ) := by
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*T/δ)).le
    have hmono : ⌈2*B/δ⌉₊ ≤ ⌈2*T/δ⌉₊ := Nat.ceil_mono (by gcongr)
    unfold a
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) ((Nat.cast_le.mpr hmono).trans
      (hceil.trans (by rw [mul_div_assoc]; linarith)))
  have hu : ((jointSize B δ + 1 : ℕ) : ℝ) ≤ 2 * ((2:ℝ)^2 * (T/δ))^3 := by
    change ((a^3+1:ℕ) : ℝ) ≤ _
    push_cast
    linarith [one_le_pow₀ (n:=3) ha, pow_le_pow_left₀ (by linarith) hx 3]
  refine (lg_mono (by positivity) hu).trans ?_
  rw [lg_mul (by norm_num) (by positivity), lg_pow (by positivity),
    lg_mul (by norm_num) (by positivity), lg_pow (by norm_num), lg_div hT' hd, lg_two]
  norm_num
  linarith

end Arbitrary.Sampling
