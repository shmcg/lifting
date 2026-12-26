module

public import Lifting.FourBit.SoS.Scales
public import Lifting.FourBit.SoS.Recovery
public import Lifting.FourBit.SoS.FinalDegree

/-! # Uniform choice of the dyadic scale and conversion to an exponential rate -/

@[expose] public section

noncomputable section
namespace SOSLift
open Real Scales
open scoped MatrixOrder Matrix.Norms.L2Operator

def floorError (m : ℕ) := 64 * (1 / 2 : ℝ) ^ ((2:ℕ)^m / 4096)
def tiltRate := FinalDegree.rate 0 (1/32)
lemma tiltRate_pos : 0 < tiltRate := FinalDegree.rate_pos (by norm_num)

lemma tiltRate_eq {a b : ℝ} (h : b-a = 1/32) :
    FinalDegree.rate a b = tiltRate := by
  simp only [tiltRate, FinalDegree.rate, Local.degreeTilt, h, sub_zero]

def err (m d : ℕ) (B r : ℝ) :=
  floorError m + (1 + floorError m)*δ (m+1) +
    2 * r * (1 + floorError m) * exp ((P m B (m+1) - tiltRate * d)/2)

lemma η_eq (k : ℕ) : floorError (k+12) = 64 * exp (-(log 2) * 2^k) := by
  have he : (2:ℕ)^(k+12) / 4096 = 2^k := by
    rw [pow_add,show (2:ℕ)^12 = 4096 by norm_num, Nat.mul_div_cancel _ (by decide)]
  rw [floorError, he, one_div, inv_pow, neg_mul, exp_neg]
  congr 2
  rw [mul_comm, show (2:ℝ)^k = ((2^k : ℕ) : ℝ) by norm_cast, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]

lemma δ_le (k : ℕ) : δ (k+12+1) ≤ exp (-(log 2) * 2^k) := by
  have h := η_eq k
  unfold floorError at h
  rw [show (2:ℕ)^(k+12) / 4096 = 2^k by
    rw [pow_add,show (2:ℕ)^12 = 4096 by norm_num, Nat.mul_div_cancel _ (by decide)]] at h
  have he : exp (-(log 2) * 2^k) = (1/2:ℝ)^((2:ℕ)^k) := by linarith
  rw [he, δ]
  have hp : (2:ℕ)^k ≤ 2^(k+12+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans _ (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hp)
  have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1:ℝ)/8 ≤ 1/2)
     ((2:ℕ)^(k+12+1))
  linarith [show 0 ≤ (1/8:ℝ)^((2:ℕ)^(k+12+1)) by positivity]

lemma cutoff_le {B : ℝ} (hB : 0 < B) (k : ℕ) :
    P (k+12) B (k+12+1) ≤ (2048*B*exp 20) * 2^k := by
  have hu := (P_bounds (k+12) (k+12+1) le_rfl hB.le).2
  rw [(last_lengths _).2, pow_add] at hu
  linarith


/-- No asymptotic notation or large-degree side condition is needed:
round 1 + αd down to a power of two. -/
theorem choose_scale {B : ℝ} (hB : 0 < B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ d : ℕ, ∃ m : ℕ, ∀ r : ℝ, 1 ≤ r →
      err m d B r ≤ C * r * exp (-c * d) := by
  let D := 2048*B*exp 20
  have hD : 0 < D := by unfold D; positivity
  have hv := tiltRate_pos
  have hl : 0 < log 2 := log_pos (by norm_num)
  let α := tiltRate / (2 * D)
  have hα : 0 < α := by unfold α; positivity
  have ha : D*α = tiltRate / 2 := by unfold α; field_simp
  let c := min (log 2 * α / 2) (tiltRate/4)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c,129 + 130 * exp (D/2),hc,by positivity,?_⟩
  intro d
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near
    (show (1:ℝ) ≤ 1 + α*d from le_add_of_nonneg_right (by positivity))
    (by norm_num : (1:ℝ) < 2)
  refine ⟨k+12,?_⟩
  intro r hr
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (log 2*α/2) (tiltRate/4))
    (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (log 2*α/2) (tiltRate/4))
    (Nat.cast_nonneg d : (0:ℝ) ≤ _)
  change c*d ≤ _ at h1 h2
  rw [pow_succ] at hhi
  have h0 : exp (-(log 2) * 2^k) ≤ exp (-c*d) := by
    apply exp_le_exp.mpr
    linarith only [hl, h1, mul_lt_mul_of_pos_left hhi hl]
  have hη : floorError (k+12) ≤ 64 * exp (-c*d) := by
    rw [η_eq]; exact mul_le_mul_of_nonneg_left h0 (by norm_num)
  have hη' : 1 + floorError (k+12) ≤ 65 := by
    linarith [mul_le_mul_of_nonneg_left
      (exp_le_one_iff.mpr (show -c*(d:ℝ) ≤ 0 from mul_nonpos_of_nonpos_of_nonneg
       (by linarith) (by positivity))) (by norm_num : (0:ℝ) ≤ 64)]
  have ht : exp ((P (k+12) B (k+12+1) - tiltRate * d)/2) ≤ exp (D/2)*exp (-c*d) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hP : P (k+12) B (k+12+1) ≤ D * (1+α*d) :=
      (cutoff_le hB k).trans (mul_le_mul_of_nonneg_left hlo hD.le)
    linarith only [hP,h2,congrArg (fun y : ℝ => y*d) ha]
  have hr' : 0 ≤ r := by linarith
  have term := mul_le_mul hη' ((δ_le k).trans h0) (delta_bounds _).1.le (by norm_num)
  have term' := mul_le_mul
    (mul_le_mul_of_nonneg_left hη' (show (0:ℝ) ≤ 2*r by positivity)) ht
      (by positivity) (by positivity)
  unfold err
  linarith only [term,term',hη,mul_le_mul_of_nonneg_right hr (Real.exp_pos (-c*d)).le]

theorem smooth_mono {n r d : ℕ} {x y : ℝ}
    (hs : Smooth (Fin n) (Fin r) d x) (h : x ≤ y) :
    Smooth (Fin n) (Fin r) d y := by
  intro A hA ha
  obtain ⟨k,H,hH,he⟩ := hs A hA ha
  exact ⟨k,H,hH,he.trans h⟩
end SOSLift
