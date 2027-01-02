module

public import Lifting.Balanced.Smooth.Tree
public import Lifting.Balanced.Smooth.Local
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Dyadic cutoffs for both stages

All scales are expressed via ordinary natural powers of the fourth root of two.
Each cutoff is a rate times the preceding interval length. This representation
isolates the product of two near-one factors that must stay bounded.
-/

noncomputable section
namespace SmoothLift.Scales

open Real

def q : ℝ := √2
def p : ℝ := √q

lemma qsq : q ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma psq : p ^ 2 = q := Real.sq_sqrt (show 0 ≤ √2 by positivity)
lemma q_bounds : 7 / 5 ≤ q ∧ q ≤ 3 / 2 := by
  unfold q
  exact ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)⟩
lemma p_bound : 9 / 8 ≤ p := by
  unfold p
  exact (Real.le_sqrt (by norm_num) (by linarith [q_bounds.1])).mpr (by linarith [q_bounds.1])
lemma qp : 0 < q := by linarith [q_bounds.1]
lemma pp : 0 < p := by linarith [p_bound]

def rate (h ε : ℕ → ℝ) (R : ℝ) : ℕ → ℝ
  | 0 => R
  | i+1 => (1 + 8 * ε i) * (1 + 4 * h i) * rate h ε R i

def cut (h ε : ℕ → ℝ) (R : ℝ) (i : ℕ) : ℝ := rate h ε R i * h i

theorem cut_step (h ε : ℕ → ℝ) (R : ℝ) (i : ℕ) (hh : 0 < h i) :
    cut h ε R (i+1) = (1 + 8 * ε i) * (h (i+1) * (1 / h i + 4)) * cut h ε R i := by
  unfold cut
  rw [rate]
  field_simp

lemma rate_bounds (h ε : ℕ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hh : ∀ i, 0 ≤ h i) (he : ∀ i, 0 ≤ ε i)
    (E : ℕ → ℝ) (hE0 : 0 ≤ E 0) (hE : ∀ i, E i + 8 * ε i + 4 * h i ≤ E (i+1))
    (i : ℕ) : R ≤ rate h ε R i ∧ rate h ε R i ≤ R * exp (E i) := by
  induction i with
  | zero =>
    rw [rate]
    exact ⟨le_rfl, le_mul_of_one_le_right hR (Real.one_le_exp_iff.mpr hE0)⟩
  | succ i ih =>
    have hb := hh i
    have ha := he i
    rw [rate]
    constructor
    · refine ih.1.trans <| le_mul_of_one_le_left (hR.trans ih.1) ?_
      exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    · have h1 : (1 + 8 * ε i) * (1 + 4 * h i) ≤ exp (8 * ε i) * exp (4 * h i) :=
        mul_le_mul (by linarith [Real.add_one_le_exp (8 * ε i)])
          (by linarith [Real.add_one_le_exp (4 * h i)]) (by positivity) (by positivity)
      refine (mul_le_mul h1 ih.2 (hR.trans ih.1) (by positivity)).trans ?_
      rw [← Real.exp_add, mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hE i])) hR

def h (m i : ℕ) : ℝ := 2^i / (32 * 2^m)
def eps (i : ℕ) : ℝ := 1 / (8 * p^i)
def L (m : ℕ) := cut (h m) eps (2048 * 32 * 2^m)

lemma hpos (m i : ℕ) : 0 < h m i := by unfold h; positivity
lemma hstep (m i : ℕ) : h m (i+1) = 2 * h m i := by
  unfold h
  rw [pow_succ]
  ring

lemma eps_bounds (i : ℕ) : 0 < eps i ∧ eps i ≤ 1/8 := by
  have a := pp
  unfold eps
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith [p_bound])))⟩

lemma L_bounds (m i : ℕ) (hi : i ≤ m) :
    2048 * 2^i ≤ L m i ∧ L m i ≤ 2048 * exp 10 * 2^i := by
  let E := fun j => 9 * (1 - 1 / p^j) + 4 * h m j
  have a := pp
  have hE0 : 0 ≤ E 0 := by simp [E, (hpos m 0).le]
  have hE (j : ℕ) : E j + 8 * eps j + 4 * h m j ≤ E (j+1) := by
    dsimp only [E, eps]
    rw [hstep, pow_succ]
    field_simp
    linarith [p_bound]
  have b := rate_bounds (h m) eps (2048 * 32 * 2^m) (by positivity)
    (fun j => (hpos m j).le) (fun j => (eps_bounds j).1.le) E hE0 hE i
  have hc : h m i ≤ 1/32 := by
    unfold h
    field_simp
    exact pow_le_pow_right₀ (by norm_num) hi
  have hd : E i ≤ 10 := by
    dsimp only [E]
    linarith [show 0 ≤ 1 / p^i by positivity]
  unfold L cut
  have hf : 2048 * 32 * 2^m * h m i = 2048 * 2^i := by
    unfold h
    field_simp
  constructor
  · exact hf ▸ (mul_le_mul_of_nonneg_right b.1 (hpos m i).le)
  · refine (mul_le_mul_of_nonneg_right b.2 (hpos m i).le).trans ?_
    rw [mul_right_comm, hf, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hd) (by norm_num)) (by positivity)

/-- The exponential loss parameter in the first sequence of cuts. -/
theorem first_exponent (m i : ℕ) (hi : i ≤ m) :
    32 * q^i ≤ (eps i)^2 * L m i * min 1 (h m (i+1) * (1 / h m i + 4)) := by
  have a := hpos m i
  have b := pp
  have hc : 1 ≤ h m (i+1) * (1 / h m i + 4) := by
    rw [hstep]
    field_simp
    linarith
  rw [min_eq_left hc, mul_one]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (L_bounds m i hi).1 (sq_nonneg _))
  unfold eps
  rw [div_pow, mul_pow, ← pow_mul, mul_comm i 2, pow_mul, psq]
  have hq : q^i * q^i = 2^i := by rw [← mul_pow, ← pow_two, qsq]
  have hqp := qp
  field_simp
  linarith

/-- The index 0 is the lower bound on the preceding synchronization interval.
The index i+1 is the actual length kᵢ of correction step i. -/
def k (m : ℕ) : ℕ → ℝ
  | 0 => 1 / 16
  | j+1 => q^j / (32 * q^m)

def e (m j : ℕ) : ℝ := p^j / (8 * p^m)
def P (m : ℕ) (B : ℝ) := cut (k m) (e m) (16 * B * 2^m)

lemma kpos (m j : ℕ) : 0 < k m j := by
  have a := qp
  cases j <;> rw [k] <;> positivity

lemma epos (m j : ℕ) : 0 < e m j := by
  have a := pp
  unfold e
  positivity

lemma e_bound (m j : ℕ) (hj : j ≤ m) : e m j ≤ 1/8 := by
  have a := pp
  unfold e
  field_simp
  exact pow_le_pow_right₀ (by linarith [p_bound]) hj

lemma k_bound (m j : ℕ) : k m (j+1) ≤ 3/2 * k m j := by
  have a := qp
  cases j with
  | zero =>
    rw [k, k]
    have := one_le_pow₀ (show (1:ℝ) ≤ q by linarith [q_bounds.1]) (n:=m)
    field_simp
    linarith
  | succ j =>
    rw [k, k, pow_succ]
    field_simp
    linarith [q_bounds.2]

lemma P_bounds (m j : ℕ) (hj : j ≤ m+1) {B : ℝ} (hB : 0 ≤ B) :
    16 * B * 2^m * k m j ≤ P m B j ∧
    P m B j ≤ 16 * B * 2^m * exp 20 * k m j := by
  let E := fun i : ℕ => 1 + 8 * (p^i / p^m) + (q^i / q^m) + if i = 0 then 0 else 1
  have a := pp
  have b := qp
  have hE0 : 0 ≤ E 0 := by simp only [E]; positivity
  have hE (i : ℕ) : E i + 8 * e m i + 4 * k m i ≤ E (i+1) := by
    have hp : 8 * (p^i / p^m) + 8 * e m i ≤ 8 * (p^(i+1) / p^m) := by
      unfold e
      rw [pow_succ]
      field_simp
      linarith [p_bound]
    have hq : q^i / q^m + (if i = 0 then (0:ℝ) else 1) + 4 * k m i ≤
        q^(i+1) / q^m + 1 := by
      cases i with
      | zero =>
        simp [k]
        have hc : 1 / q^m ≤ q / q^m :=
          div_le_div_of_nonneg_right (by linarith [q_bounds.1]) (by positivity)
        rw [one_div] at hc; linarith
      | succ i =>
        simp only [Nat.succ_ne_zero, ite_false, k]
        rw [add_right_comm (_ / _) 1 _, add_le_add_iff_right]
        repeat rw [pow_succ]
        field_simp
        nlinarith [q_bounds.1]
    simp only [E, Nat.succ_ne_zero, ite_false]
    linarith
  have hc := rate_bounds (k m) (e m) (16 * B * 2^m) (by positivity)
    (fun i => (kpos m i).le) (fun i => (epos m i).le) E hE0 hE j
  have hp : p^j / p^m ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hl : p ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith [q_bounds.2])
    refine (pow_le_pow_right₀ (by linarith [p_bound] : 1 ≤ p) hj).trans ?_
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have hq : q^j / q^m ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    refine (pow_le_pow_right₀ (by linarith [q_bounds.1] : 1 ≤ q) hj).trans ?_
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [q_bounds.2]) (by positivity)
  have hbound : E j ≤ 20 := by
    unfold E
    split <;> linarith
  exact ⟨mul_le_mul_of_nonneg_right hc.1 (kpos m j).le,
    mul_le_mul_of_nonneg_right (hc.2.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hbound) (by positivity))) (kpos m j).le⟩

/-- The exponential loss parameter at correction step j, with the exact
constants used by the proof. -/
theorem correction_exponent (m j : ℕ) (hj : j ≤ m)
    {B : ℝ} (hB : 2048 ≤ B) :
    10 * 2^j ≤ (e m j)^2 * P m B j *
      min 1 (k m (j+1) * (1 / k m j + 4)) := by
  have a := pp
  have b := qp
  have hc := kpos m j
  have hd := kpos m (j+1)
  have he : 0 ≤ B := by linarith
  have hbase := (P_bounds m j (Nat.le_succ_of_le hj) he).1
  have hstep : (2/3) * k m (j+1) ≤ k m j * min 1 (k m (j+1) * (1 / k m j + 4)) := by
    rw [mul_min_of_nonneg _ _ hc.le]
    apply le_min
    · linarith [k_bound m j]
    · field_simp
      linarith
  calc
    _ ≤ (e m j)^2 * (16 * B * 2^m) * ((2/3) * k m (j+1)) := by
      unfold e
      rw [k, div_pow, mul_pow]
      have hpow (l : ℕ) : (p^l)^2 = q^l := by
        rw [← pow_mul, mul_comm l 2, pow_mul, psq]
      have hpow' (l : ℕ) : q^l * q^l = 2^l := by rw [← mul_pow, ← pow_two, qsq]
      rw [hpow, hpow]
      field_simp
      ring_nf
      rw [pow_mul, pow_mul, pow_two, hpow', pow_two, hpow']
      linarith only [mul_le_mul_of_nonneg_right hB (by positivity : (0:ℝ) ≤ 2^m * 2^j),
        show (0:ℝ) ≤ 2^m * 2^j by positivity]
    _ ≤ (e m j)^2 * (16 * B * 2^m) *
        (k m j * min 1 (k m (j+1) * (1 / k m j + 4))) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (e m j)^2 * (16 * B * 2^m * k m j) *
        min 1 (k m (j+1) * (1 / k m j + 4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase (sq_nonneg _))
      (le_min (by norm_num) (by positivity))

/-- Relative error target before correction j. -/
def δ (j : ℕ) : ℝ := (1 / 8 : ℝ)^((2:ℕ)^j) / 4

theorem delta_zero : δ 0 = 1 / 32 := by norm_num [δ]

theorem delta_next (j : ℕ) : δ (j+1) = 4 * (δ j)^2 := by
  unfold δ
  rw [pow_succ, pow_mul]
  ring

theorem delta_bounds (j : ℕ) : 0 < δ j ∧ δ j ≤ 1 / 32 := by
  unfold δ
  constructor
  · positivity
  · linarith [pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/8)
      (by norm_num) (by positivity : (2:ℕ)^j ≠ 0)]

/-- This proves that the exponential cutoff error is negligible in (6). -/
theorem correction_tail (j : ℕ) : exp (-10 * 2^j) ≤ (δ j)^2 := by
  have big : (1024 : ℝ) ≤ exp 10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) 10
    rw [← Real.exp_natCast_mul] at h
    norm_num at h
    exact h
  have little : exp (-10) ≤ 1 / 1024 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) big
  have pwr : exp (-10 * 2^j) = (exp (-10))^((2 : ℕ)^j) := by
    rw [← Real.exp_natCast_mul]
    push_cast
    rw [mul_comm]
  rw [pwr]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le little _).trans ?_
  rw [show (1/1024:ℝ) = (1/8)^2 * (1/16) by norm_num, mul_pow, ← pow_mul,
    mul_comm (2:ℕ) ((2:ℕ)^j), pow_mul]
  unfold δ
  have hh := pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
    (by positivity : (2:ℕ)^j ≠ 0)
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans (le_of_eq ?_)
  ring

/-- The first-stage intervals have the required short total duration. -/
theorem first_time (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), h m i < 1 / 16 := by
  have hs (l : ℕ) : ∑ i ∈ Finset.range l, (2:ℝ)^i = 2^l - 1 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  unfold h
  rw [← Finset.sum_div, hs, pow_succ]
  field_simp
  linarith

/-- The partial sum controls the time charged to each individual restart. -/
theorem child_time (m j : ℕ) :
    ∑ i ∈ Finset.range (j+2), h m i ≤ 2^(j+2) / (32 * 2^m : ℝ) := by
  have hs (l : ℕ) : ∑ i ∈ Finset.range l, (2:ℝ)^i ≤ 2^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  unfold h
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (hs _) (by positivity)

theorem correction_time (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), k m (i+1) < 1 / 8 := by
  have a := qp
  have hs (l : ℕ) : ∑ i ∈ Finset.range (l+1), q^i < 4 * q^l := by
    induction l with
    | zero => norm_num
    | succ l ih =>
      rw [Finset.sum_range_succ _ (l+1), pow_succ]
      linarith [show (0:ℝ) ≤ q^l by positivity, mul_le_mul_of_nonneg_left q_bounds.1 (by positivity : 0 ≤ q^l)]
  simp only [k]
  rw [← Finset.sum_div]
  field_simp
  linarith [hs m]

theorem last_lengths (m : ℕ) : h m m = 1 / 32 ∧ k m (m+1) = 1 / 32 := by
  have a := qp
  constructor
  · unfold h; field_simp
  · rw [k]; field_simp

/-- The same linear synchronization cutoff works for every success, regardless
of its age. Its relative loss is at most the synchronization charge in (3). -/
theorem synchronize (m : ℕ) (t : ℝ) (ht : 1/16 ≤ t) (ht' : t ≤ 1/4) :
    (1 + 8 * (1/8)) * (t * (1 / h m m + 4)) * L m m ≤
      (20 * 2048 * exp 10) * 2^m ∧
    exp (-(1/8:ℝ)^2 * L m m * min 1 (t * (1 / h m m + 4))) ≤
      exp (-32 * 2^m) := by
  obtain ⟨hl, hu⟩ := L_bounds m m le_rfl
  rw [(last_lengths m).1, min_eq_left (show 1 ≤ t * (1 / (1/32:ℝ) + 4) by linarith)]
  constructor
  · have hnn : 0 ≤ L m m := le_trans (by positivity) hl
    have h' := mul_le_mul_of_nonneg_right ht' hnn
    linarith
  · exact Real.exp_le_exp.mpr (by linarith)

open SmoothLift.Local

/-- Specialization of the conditional transfer factor on every doubling step. -/
theorem attempt_tilt (m i : ℕ) (hi : i ≤ m)
    {l : ℝ} (hl : l ≤ L m i) :
    let u := h m (i+1) * (1 / h m i + 4)
    exp (tilt₁ (eps i) u * l - tilt₂ (eps i) u * L m (i+1)) ≤ Tree.discard i := by
  intro u
  have a := hpos m (i+1)
  have b := hpos m i
  have hu : 0 < u := by unfold u; positivity
  have hL : 0 ≤ L m i := le_trans (by positivity) (L_bounds m i hi).1
  refine (tilt_cutoff (eps_bounds i).1 (eps_bounds i).2 hu hL hl
    (show (1+8*eps i)*u*L m i ≤ L m (i+1) from
      (cut_step (h m) eps _ i b).symm.le)).trans ?_
  apply Real.exp_le_exp.mpr
  change _ ≤ -32 * q^i
  unfold u
  linarith only [first_exponent m i hi]

/-- Specialization of the tilt estimate when bringing successes to time 1/2. -/
theorem sync_tilt (m : ℕ) (t : ℝ) (ht : 1/16 ≤ t) (ht' : t ≤ 1/4) :
    let u := t * (1 / h m m + 4)
    exp (tilt₁ (1/8) u * L m m - tilt₂ (1/8) u * ((20 * 2048 * exp 10) * 2^m)) ≤
      exp (-32 * 2^m) := by
  intro u
  have a := hpos m m
  have b : 0 < t := by linarith
  have hu : 0 < u := by unfold u; positivity
  have hL : 0 ≤ L m m := le_trans (by positivity) (L_bounds m m le_rfl).1
  obtain ⟨h1,h2⟩ := synchronize m t ht ht'
  exact (tilt_cutoff (ε := 1/8) (by norm_num) le_rfl hu hL le_rfl h1).trans h2

/-- Specialization of the tilt estimate supplying the hypothesis of the
quadratic correction at every step, including its first application. -/
theorem correction_tilt (m j : ℕ) (hj : j ≤ m)
    {B l : ℝ} (hB : 2048 ≤ B) (hl : l ≤ P m B j) :
    let u := k m (j+1) * (1 / k m j + 4)
    exp (tilt₁ (e m j) u * l - tilt₂ (e m j) u * P m B (j+1)) ≤ (δ j)^2 := by
  intro u
  have a := kpos m (j+1)
  have b := kpos m j
  have hu : 0 < u := by unfold u; positivity
  have hB0 : 0 ≤ B := by linarith
  have hP : 0 ≤ P m B j :=
    le_trans (by positivity) (P_bounds m j (Nat.le_succ_of_le hj) hB0).1
  refine (tilt_cutoff (epos m j) (e_bound m j hj) hu hP hl
    (show (1+8*e m j)*u*P m B j ≤ P m B (j+1) from
      (cut_step (k m) (e m) _ j b).symm.le)).trans (le_trans ?_ (correction_tail j))
  apply Real.exp_le_exp.mpr
  unfold u
  linarith only [correction_exponent m j hj hB]
end SmoothLift.Scales
