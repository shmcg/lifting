import Lifting.Revision.RootDefs

/-!
# One-sided polynomial approximation on the odd grid

Write x=s/n. At a dyadic length 2^k comparable to n√η, the gap 1-F
is at least a constant multiple of η everywhere on the grid.
The correction D/(4n) therefore reduces the square by more than η
and by at most 1/2, leaving room for a uniform sampling error.
-/
noncomputable section
namespace CliquePSD
open Balanced Real
variable {x η : ℝ} {n : ℕ}

lemma kernel_id (k : ℕ) (x : ℝ) :
    G k x = 4^k * F k x ∧ x * D k x = 1 - F k x := by
  induction k with
  | zero => simp [G,D,F]
  | succ k ih =>
    constructor
    · rw [G,F,pow_succ,ih.1]; ring
    · rw [D,F,mul_add,ih.2]; ring

lemma kernel_range (hx : x^2 ≤ 1) (k : ℕ) :
    (0 ≤ x^2 * G k x ∧ x^2 * G k x ≤ 1) ∧ (0 ≤ F k x ∧ F k x ≤ 1) := by
  induction k with
  | zero => simpa [G,F] using And.intro (sq_nonneg x) hx
  | succ k ih =>
    obtain ⟨⟨ha,hb⟩,hc,hd⟩ := ih
    rw [F,G,show x^2 * (4 * G k x * (1 - x^2 * G k x)) =
        4 * (x^2*G k x) * (1 - x^2 * G k x) by ring]
    refine ⟨⟨mul_nonneg (by positivity) (sub_nonneg.mpr hb),?_⟩,
      mul_nonneg hc (sub_nonneg.mpr hb), (mul_le_of_le_one_right hc (by linarith)).trans hd⟩
    nlinarith only [sq_nonneg (1 - 2*(x^2*G k x))]

lemma kernel_gap (hx : x^2 ≤ 1) {k : ℕ} (he : η ≤ 1/4096)
    (hs : 64*η ≤ 4^k*x^2) : 16*η ≤ 1 - F (k+1) x := by
  obtain ⟨⟨ha,_⟩,hb,hc⟩ := kernel_range hx k
  rw [F]
  rcases le_total (F k x) (1/2) with h|h
  · linarith [mul_nonneg hb ha]
  have hp : 1/4 ≤ F k x ^ 2 := by nlinarith
  have hq := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4^k*x^2 by positivity)
  rw [(kernel_id k x).1]
  linarith

lemma dyadic_length {t : ℝ} (ht : 1 ≤ t) :
    ∃ k : ℕ, 8*t ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 16*t := by
  have he := pow_unbounded_of_one_lt (8*t) (show (1:ℝ) < 2 by norm_num)
  let k := Nat.find he
  have hk : 8*t < (2:ℝ)^k := Nat.find_spec he
  refine ⟨k,hk.le,?_⟩
  have hp : k ≠ 0 := by intro h; rw [h,pow_zero] at hk; linarith
  have hh : 2^(k-1) ≤ 8*t := le_of_not_gt (Nat.find_min he (show k-1 < k by omega))
  rw [← Nat.sub_add_cancel (show 1 ≤ k by omega),pow_succ]
  linarith

lemma square_margin {s e : ℝ} (hs : 1 ≤ s^2) (hl : 4*η ≤ s*e)
    (hu : s*e ≤ 1/4) (hη : 0 ≤ η) :
    s^2 - 1/2 ≤ (s-e)^2 ∧ (s-e)^2 ≤ s^2 - 4*η := by
  have h₁ : 0 ≤ s*e := by linarith
  have h₂ : e^2 ≤ (s*e)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) hs
  have h₃ : (s*e)^2 ≤ s*e := by nlinarith
  constructor <;> linarith [sq_nonneg e]

lemma root_margin (ho : Odd n) (hn : 3 ≤ n) (he : 0 ≤ η) (he' : η ≤ 1/4096)
    {k : ℕ} (hk : 8 * (n * √η) ≤ (2:ℝ)^k) (z : Word n) :
    OddMid.signs z ^ 2 - 1/2 ≤ root (k+1) z ^ 2 ∧
      root (k+1) z ^ 2 ≤ OddMid.signs z ^ 2 - 4*η := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let s := OddMid.signs z
  let x := s/n
  have hs : 1 ≤ s^2 := by
    have h := CliqueLP.slack_nonneg (a:=0) le_rfl z
    rw [CliqueLP.slack,Nat.odd_iff.mp ho,Nat.cast_one] at h
    unfold s OddMid.signs
    linarith
  have hx : x^2 ≤ 1 := by
    rw [show x = s/n from rfl,div_pow]
    exact (div_le_one (by positivity)).mpr (sum_sq z)
  have hm : 64*η ≤ 4^k*x^2 := by
    have h := pow_le_pow_left₀ (by positivity) hk 2
    rw [← pow_mul, mul_comm k, pow_mul, show (2:ℝ)^2 = 4 by norm_num] at h
    rw [mul_pow, mul_pow,Real.sq_sqrt he] at h
    rw [show x = s/n from rfl,div_pow,← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact le_trans (by linarith : 64*η*n^2 ≤ (4:ℝ)^k)
      (le_mul_of_one_le_right (by positivity) hs)
  have hD : s * (D (k+1) x / (4*n)) = (1 - F (k+1) x) / 4 := by
    rw [← (kernel_id _ _).2]
    change s * (D (k+1) x / (4*n)) = (s/n * D (k+1) x) / 4
    ring
  apply square_margin hs _ _ he
  · change 4*η ≤ s * (D (k+1) x / (4*n))
    rw [hD]
    linarith [kernel_gap hx he' hm]
  · change s * (D (k+1) x / (4*n)) ≤ 1/4
    rw [hD]
    linarith [(kernel_range hx (k+1)).2.1]

def accuracy (n : ℕ) : ℝ := 1/(8*(n:ℝ)^3)

lemma root_robust (ho : Odd n) (hn : 3 ≤ n) (he : 1/(n:ℝ)^2 ≤ η) (he' : η ≤ 1/4096)
    {k : ℕ} (hk : 8 * (n * √η) ≤ (2:ℝ)^k) (z : Word n)
    {v : ℝ} (hv : |v-root (k+1) z| ≤ accuracy n) :
    OddMid.signs z ^ 2 - 1 ≤ v^2 ∧ v^2 ≤ OddMid.signs z ^ 2 - η := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hη := le_trans (by positivity : 0 ≤ 1/(n:ℝ)^2) he
  obtain ⟨hl,hu⟩ := root_margin ho hn hη he' hk z
  have hm : |root (k+1) z| ≤ n := by
    have hs : OddMid.signs z ^ 2 ≤ (n:ℝ)^2 := sum_sq z
    nlinarith [sq_abs (root (k+1) z)]
  have hδ : accuracy n ≤ 1 := by
    unfold accuracy
    exact div_le_self zero_le_one (by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ n by linarith) (n:=3)])
  have ha : |v+root (k+1) z| ≤ 3*n := by
    have hh := abs_add_le (v-root (k+1) z) (root (k+1) z)
    rw [sub_add_cancel] at hh
    linarith [abs_add_le v (root (k+1) z)]
  have hb : |v^2 - root (k+1) z ^ 2| ≤ η := by
    rw [sq_sub_sq,abs_mul]
    refine (mul_le_mul ha hv (abs_nonneg _) (by positivity)).trans (le_trans ?_ he)
    unfold accuracy
    field_simp
    norm_num
  exact ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).2]⟩

end CliquePSD
