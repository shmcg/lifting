module
public import Lifting.FourBit.Fiber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! A shared rank-one subdistribution whose simultaneous approximation needs
width Ω(√n). Completing by one answer gives shared nonnegative rank two. -/
@[expose] public section
noncomputable section
namespace FourBit.Positive.Barrier
open Finset Real
open scoped BigOperators
variable {n d : ℕ}

private theorem average_cons {α : Type} [Fintype α] (f : (Fin (n+1) → α) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : Fin n → α, 𝔼 a, f (cons a x) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => α) _ _ (fun _ => rfl)).symm

private theorem hit_succ (s : Cube (n+1)) (j : Bool) (z : Word n) :
    hit s (cons j z) = lit (s 0) j * hit (Fin.tail s) z := by
  simp [hit, Balanced.Positive.cube, Fin.prod_univ_succ, cons, Fin.tail]


def row (x : Fin 4) : ℝ := if x = 0 then 2 else if x = 3 then -2 else 0
def dir (y : Fin 4) : ℝ := if y.val < 2 then 1 else -1
def stepSign (y : Fin 4) (z : Bool) : ℝ := if z then dir y else -dir y
def total (x : Side n) : ℝ := ∑ i, row (x i)
def exposedSum (y : Side n) (z : Word n) : ℝ := ∑ i, stepSign (y i) (z i)
def alice (t : ℝ) (x : Side n) : ℝ := (1 + sin (t * total x)) / 2
def tile (t : ℝ) (a x y : Side n) : ℝ := alice t x * (if y = a then 1 else 0)
def Junta (d : ℕ) (f : Word n → ℝ) : Prop :=
  ∃ c : Cube n → ℝ, (∀ s, 0 ≤ c s) ∧ ∀ z, f z = ∑ s with width s ≤ d, c s * hit s z

lemma alice_bounds (t : ℝ) (x : Side n) : alice t x ∈ Set.Icc (0:ℝ) 1 := by
  unfold alice
  constructor <;> linarith [abs_le.mp (abs_sin_le_one (t * total x))]

lemma tile_total (t : ℝ) (x y : Side n) : ∑ a, tile t a x y = alice t x := by
  simp [tile]

lemma exposed_cons (y : Side (n+1)) (a : Bool) (z : Word n) :
    exposedSum y (cons a z) = stepSign (y 0) a + exposedSum (Fin.tail y) z := by
  simp [exposedSum, Fin.sum_univ_succ, cons, Fin.tail]

lemma row_avg (t u : ℝ) (y : Fin 4) (z : Bool) :
    (𝔼 a : Bool, sin (t * row (sample y z a) + u)) =
    cos t * sin (t * stepSign y z + u) := by
  have h (b : ℝ) : (sin (2*t+b)+sin b)/2 = cos t * sin (t+b) := by
    rw [show 2*t+b = t+(t+b) by ring, sin_add t (t+b),
      sin_add t b, cos_add t b]
    nlinarith [congrArg (fun x : ℝ => x * sin b) (sin_sq_add_cos_sq t)]
  have h' := h u
  have hm : (sin (-2*t+u)+sin u)/2 = cos t * sin (-t+u) := by
    have h0 : (sin (2*(-t)+u)+sin u)/2 = cos (-t) * sin (-t+u) := by
      rw [show 2*(-t)+u = -t+(-t+u) by ring, sin_add (-t) (-t+u),
        sin_add (-t) u, cos_add (-t) u]
      nlinarith [congrArg (fun x : ℝ => x * sin u) (sin_sq_add_cos_sq (-t))]
    simpa only [cos_neg, mul_neg, neg_mul] using h0
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  fin_cases y <;> cases z <;>
    norm_num [sample, row, flip, stepSign, dir] <;>
    simp only [mul_comm t (2:ℝ), neg_mul] at * <;> linarith

lemma sample_avg (t u : ℝ) (y : Side n) (z : Word n) :
    (𝔼 e, sin (t * total (sampleWord y z e) + u)) =
      cos t ^ n * sin (t * exposedSum y z + u) := by
  induction n generalizing u with
  | zero => simp [total,exposedSum]
  | succ n ih =>
    have h (a : Bool) (e : Word n) : total (sampleWord y z (cons a e)) =
        row (sample (y 0) (z 0) a) + total (sampleWord (Fin.tail y) (Fin.tail z) e) := by
      simp [total,Fin.sum_univ_succ,sampleWord,cons,Fin.tail]
    have hz : exposedSum y z = stepSign (y 0) (z 0) + exposedSum (Fin.tail y) (Fin.tail z) := by
      simp [exposedSum,Fin.sum_univ_succ,Fin.tail]
    rw [average_cons]
    simp_rw [h, mul_add, add_assoc, row_avg, ← Finset.mul_expect,
      ← add_assoc, add_comm (t * stepSign _ _) (t * total _), add_assoc, ih]
    rw [hz, pow_succ]
    ring_nf

lemma word_cos (t u : ℝ) (y : Side n) :
    (𝔼 z, cos (t * exposedSum y z + u)) = cos t ^ n * cos u := by
  induction n generalizing u with
  | zero => simp [exposedSum]
  | succ n ih =>
    have ha (v : ℝ) : (𝔼 a, cos (t * stepSign (y 0) a + v)) = cos t * cos v := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      unfold stepSign dir
      by_cases he : (y 0).val < 2 <;>
        simp [he, cos_add]
    rw [average_cons]
    simp_rw [exposed_cons, mul_add, add_assoc, ha, ← Finset.mul_expect, ih]
    rw [pow_succ]
    ring

lemma profile_tile (t : ℝ) (a : Side n) (z : Word n) :
    prof (tile t a) z =
      ((1 + cos t ^ n * sin (t * exposedSum a z)) / 2) / (Fintype.card (Side n) : ℝ) := by
  rw [prof_eq_sample, Fintype.expect_eq_sum_div_card]
  simp only [tile, ← Finset.expect_mul]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have h := sample_avg t 0 a z
  simp only [add_zero] at h
  simp only [alice, ← Finset.expect_div, expect_add_distrib, Fintype.expect_const,h]

lemma one_step (a : Option Bool) (y : Fin 4) (t v : ℝ) :
    (𝔼 b, lit a b * sin (t * stepSign y b + v)) =
    (𝔼 b, lit a b) * (cos t * sin v +
      (width1 a : ℝ) * (sin t * stepSign y (a.getD false)) * cos v) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  rcases a with _ | (_|_) <;> by_cases he : y.val < 2 <;>
    simp [lit, stepSign, dir, he, width1, sin_add] <;> ring

lemma cosine_bound (s : Cube n) (y : Side n) (t : ℝ) :
    |𝔼 z, hit s z * cos (t * exposedSum y z)| ≤ 𝔼 z, hit s z := by
  apply (Finset.abs_expect_le _ _).trans
  apply expect_le_expect
  intro z _
  rw [abs_mul, abs_of_nonneg (hit_nn _ _)]
  exact mul_le_of_le_one_right (hit_nn _ _) (abs_cos_le_one _)

lemma cube_bound (s : Cube n) (y : Side n) (t : ℝ) :
    |𝔼 z, hit s z * sin (t * exposedSum y z)| ≤
      (width s : ℝ) * |sin t| * (𝔼 z, hit s z) := by
  induction n with
  | zero => simp [width, exposedSum]
  | succ n ih =>
    let f := Fin.tail s
    let g := Fin.tail y
    let a := s 0
    let b := stepSign (y 0) (a.getD false)
    have hb : |b| = 1 := by unfold b stepSign dir; split_ifs <;> norm_num
    have hm : 0 ≤ 𝔼 j, lit a j := expect_nonneg (fun _ _ => lit_nn _ _)
    have h (z : Word n) :
        (𝔼 j, hit s (cons j z) * sin (t * exposedSum y (cons j z))) =
        (𝔼 j, lit a j) * (cos t * (hit f z * sin (t * exposedSum g z)) +
          (width1 a : ℝ) * (sin t * b) * (hit f z * cos (t * exposedSum g z))) := by
      have he (j : Bool) : hit s (cons j z) * sin (t * exposedSum y (cons j z)) =
          hit f z * (lit a j * sin (t * stepSign (y 0) j + t * exposedSum g z)) := by
        rw [exposed_cons, hit_succ, mul_add]
        simp only [f,g,a]
        ring
      simp_rw [he, ← Finset.mul_expect, one_step]
      unfold b
      ring
    have hmass (z : Word n) : (𝔼 j, hit s (cons j z)) = (𝔼 j, lit a j) * hit f z := by
      simp [hit_succ, a, f, Finset.expect_mul]
    rw [average_cons,average_cons (f := fun z => hit s z)]
    simp_rw [h, hmass, ← Finset.mul_expect, expect_add_distrib, ← Finset.mul_expect]
    have hw : width s = width1 a + width f := by
      simp [width, Fin.sum_univ_succ, Fin.tail, f, a]
    rw [abs_mul, abs_of_nonneg hm, hw, Nat.cast_add]
    rw [mul_left_comm ((_ + _ : ℝ) * |sin t|)]
    apply mul_le_mul_of_nonneg_left _ hm
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_mul, hb, mul_one, Nat.abs_cast]
    have h₁ := mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one t) |>.trans (ih f g)
    refine (add_le_add h₁ (mul_le_mul_of_nonneg_left (cosine_bound f g t)
      (by positivity : 0 ≤ (width1 a : ℝ) * |sin t|))).trans_eq ?_
    unfold f a
    ring

def test (t : ℝ) (a : Side n) (z : Word n) : ℝ := sin (t * exposedSum a z) - 1/32

lemma junta_score {f : Word n → ℝ} (hf : Junta d f) (a : Side n) {t : ℝ}
    (ht : (d:ℝ) * |sin t| ≤ 1/32) : (𝔼 z, f z * test t a z) ≤ 0 := by
  obtain ⟨c,hc,he⟩ := hf
  simp_rw [he, Finset.sum_mul, Finset.expect_sum_comm]
  apply Finset.sum_nonpos
  intro s hs
  have hw : (width s : ℝ) ≤ d := by exact_mod_cast (Finset.mem_filter.mp hs).2
  have hb := (le_abs_self _).trans (cube_bound s a t)
  have hle := hb.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans ht)
    (expect_nonneg (fun _ _ => hit_nn _ _)))
  simp only [test, mul_assoc, ← Finset.mul_expect]
  apply mul_nonpos_of_nonneg_of_nonpos (hc _)
  simp only [mul_sub, expect_sub_distrib, ← Finset.expect_mul]
  linarith

lemma mean_sin (t : ℝ) (a : Side n) : (𝔼 z, sin (t * exposedSum a z)) = 0 := by
  have h := word_cos t (-(π/2)) a
  simpa only [cos_add, cos_neg, cos_pi_div_two, sin_neg, sin_pi_div_two,
    mul_zero, mul_neg, mul_one, sub_neg_eq_add, zero_add] using h

lemma mean_square (t : ℝ) (a : Side n) :
    (𝔼 z, sin (t * exposedSum a z) ^ 2) = (1 - cos (2*t)^n) / 2 := by
  have h := word_cos (2*t) 0 a
  simp only [cos_zero, add_zero, mul_one] at h
  have he (x : ℝ) : sin (t*x)^2 = (1 - cos (2*t*x))/2 := by
    rw [mul_assoc, cos_two_mul, sin_sq]
    ring
  simp_rw [he, ← Finset.expect_div, expect_sub_distrib, Fintype.expect_const,h]

lemma target_score (t : ℝ) (a : Side n) :
    (𝔼 z, prof (tile t a) z * test t a z) =
      (cos t ^ n * (1 - cos (2*t)^n) / 4 - 1/64) / (Fintype.card (Side n) : ℝ) := by
  have eq (x u k : ℝ) :
      ((1 + u * x) / 2) / k * (x-1/32) =
      ((u/2) * x^2 + (1/2 - u/64)*x - 1/64) / k := by ring
  simp_rw [profile_tile, test, eq, ← Finset.expect_div, expect_sub_distrib,
    expect_add_distrib, ← Finset.mul_expect, mean_square, mean_sin, Fintype.expect_const]
  ring

lemma choose_angle (hn : 1 ≤ n) :
    ∃ t : ℝ, 3/4 ≤ cos t ^ n ∧ cos (2*t)^n ≤ 2/3 ∧ |sin t| * √(n:ℝ) ≤ 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let a : ℝ := 1 / (4 * n)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1/4 := by
    unfold a
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hea : (n:ℝ) * a = 1/4 := by unfold a; field_simp
  let t := arccos (1-a)
  have hc : cos t = 1-a := cos_arccos (by linarith) (by linarith)
  refine ⟨t,?_,?_,?_⟩
  · rw [hc, sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -a) n)
    linarith
  · have he : cos (2*t) = 2 * (1-a)^2 - 1 := by rw [cos_two_mul,hc]
    have hp : 0 ≤ cos (2*t) := by nlinarith
    have hq : cos (2*t) ≤ 1 - 2*a := by nlinarith
    have hl : (3:ℝ)/2 ≤ (1+2*a)^n := by
      refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ 2*a) n)
      linarith
    have hm := mul_le_mul_of_nonneg_left hl (pow_nonneg hp n)
    rw [← mul_pow] at hm
    have hu : (cos (2*t)*(1+2*a))^n ≤ 1 := pow_le_one₀ (mul_nonneg hp (by linarith : 0 ≤ 1+2*a))
      (by nlinarith : cos (2*t)*(1+2*a) ≤ 1)
    linarith
  · apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_abs,Real.sq_sqrt hn0.le, sin_sq,hc]
    nlinarith [mul_nonneg hn0.le (sq_nonneg a)]

lemma one_label (a : Side n) {f : Word n → ℝ} (hf : Junta d f) {t : ℝ}
    (ht : (d:ℝ) * |sin t| ≤ 1/32) (hc : 3/4 ≤ cos t ^ n) (hc' : cos (2*t)^n ≤ 2/3) :
    (3/128 : ℝ) / Fintype.card (Side n) ≤ 𝔼 z, |prof (tile t a) z - f z| := by
  have h (z : Word n) : prof (tile t a) z * test t a z - f z * test t a z ≤
      2 * |prof (tile t a) z - f z| := by
    rw [← sub_mul, mul_comm (2:ℝ)]
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold test
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (abs_sin_le_one (t * exposedSum a z))]
  have h' := Finset.expect_le_expect (s := univ) fun z _ => h z
  rw [expect_sub_distrib, ← Finset.mul_expect, target_score] at h'
  have hb := junta_score hf a ht
  have hq : (3/64:ℝ) / Fintype.card (Side n) ≤
      (cos t ^ n * (1 - cos (2*t)^n) / 4 - 1/64) / Fintype.card (Side n) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  rw [show (3 / 128 : ℝ) / (Fintype.card (Side n) : ℝ) = (3 / 64 / (Fintype.card (Side n) : ℝ)) / 2 by ring]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply hq.trans
  apply le_trans _ (h'.trans_eq (mul_comm _ _))
  rw [sub_eq_add_neg]
  exact le_add_of_nonneg_right (neg_nonneg.mpr hb)

/-- Even with the average over words outside the list norm, a shared rank-one
subdistribution incurs constant error at width at most √n/32. -/
theorem rank_one_barrier (hn : 1 ≤ n) :
    ∃ t : ℝ, ∀ (d : ℕ), 32 * (d:ℝ) ≤ √(n:ℝ) →
    ∀ q : Side n → Word n → ℝ, (∀ a, Junta d (q a)) →
      3/128 ≤ 𝔼 z, ∑ a, |prof (tile t a) z - q a z| := by
  obtain ⟨t,hc,hc',hs⟩ := choose_angle hn
  refine ⟨t,?_⟩
  intro d hd q hq
  have ht : (d:ℝ) * |sin t| ≤ 1/32 := by
    linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (sin t))]
  rw [Finset.expect_sum_comm]
  have h := Finset.sum_le_sum (s := univ) (fun a _ => one_label a (hq a) ht hc hc')
  apply le_trans _ h
  rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

def full (t : ℝ) (a : Option (Side n)) (x y : Side n) : ℝ :=
  match a with
  | none => 1 - alice t x
  | some b => tile t b x y

def leftFactor (t : ℝ) (i : Bool) (x : Side n) : ℝ :=
  if i then alice t x else 1 - alice t x
def rightFactor (i : Bool) (y : Side n) (a : Option (Side n)) : ℝ :=
  if i then (if a = some y then 1 else 0) else (if a = none then 1 else 0)

theorem rank_two_barrier (hn : 1 ≤ n) :
    ∃ (A : Bool → Side n → ℝ) (B : Bool → Side n → Option (Side n) → ℝ),
      (∀ i x, 0 ≤ A i x) ∧ (∀ i y a, 0 ≤ B i y a) ∧
      (∀ x y, ∑ a, ∑ i, A i x * B i y a = 1) ∧
      ∀ d : ℕ, 32 * (d:ℝ) ≤ √(n:ℝ) →
      ∀ q : Option (Side n) → Word n → ℝ, (∀ a, Junta d (q a)) →
        3/128 ≤ 𝔼 z, ∑ a, |prof (fun x y => ∑ i, A i x * B i y a) z - q a z| := by
  obtain ⟨t,h⟩ := rank_one_barrier hn
  have he (a : Option (Side n)) (x y : Side n) :
      ∑ i, leftFactor t i x * rightFactor i y a = full t a x y := by
    cases a <;> simp [leftFactor,rightFactor,full,tile,eq_comm]
  refine ⟨leftFactor t,rightFactor,?_,?_,?_,?_⟩
  · intro i x
    cases i
    · exact sub_nonneg.mpr (alice_bounds t x).2
    · exact (alice_bounds t x).1
  · intro i y a
    unfold rightFactor
    split_ifs <;> norm_num
  · intro x y
    simp_rw [he,Fintype.sum_option]
    change 1 - alice t x + ∑ b, tile t b x y = 1
    rw [tile_total]; ring
  · intro d hd q hq
    simp_rw [he,Fintype.sum_option]
    refine (h d hd (fun a => q (some a)) (fun a => hq _)).trans ?_
    exact Finset.expect_le_expect fun _ _ => le_add_of_nonneg_left (abs_nonneg _)

end FourBit.Positive.Barrier
