module

public import Lifting.FourBit.Gadget
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp

/-!
# Signed recovery for the masked two-address gadget

Alice's rows are ++, +−, −+, −−. Bob's columns are +x₀, +x₁, −x₁, −x₀.
Fourier coefficients use uniform expectations, and a character on k coordinates
is charged (√2)^k.

* `recovery` bounds the recovered Fourier mass for any real factorization.
* `moments` bounds every entrywise power of a unit-ball factorization.
* `signedRecovery` normalizes an arbitrary sign realization in the supplied dimension.
* `twoMoments` recovers the two tests on the sign promise.

`Threshold.lean` combines the nine-address variant with symmetric interpolation.
-/

@[expose] public section

noncomputable section

namespace FourBit.Signed

open Finset SOSLift.Gadget
open scoped BigOperators

abbrev Word (n : ℕ) := Fin n → Fin 4
abbrev Mask (n : ℕ) := Fin n → Bool
variable {n : ℕ}

/-- Uniform conditional expectation, via the bijective sampler on each fiber. -/
def recover (M : Word n → Word n → ℝ) (z : Mask n) : ℝ :=
  𝔼 y : Word n, 𝔼 e : Mask n, M (sampleWord y z e) y

def character (s z : Mask n) : ℝ :=
  ∏ i, if s i then (if z i then (1 : ℝ) else -1) else 1

def weight (s : Mask n) : ℕ := (univ.filter fun i => s i).card

/-- Weighted Fourier ℓ₁ norm on the logical cube. -/
def mass (P : Mask n → ℝ) : ℝ :=
  ∑ s : Mask n, (√2) ^ weight s * |𝔼 z, P z * character s z|

/-- Squared norm for the uniform law. -/
def energy (u : Word n → ℝ) : ℝ := 𝔼 x, (u x)^2

private def atom (t : Bool) (a b : Fin 4) : ℝ :=
  if t then √2 * sign a b else 1

private def coeff (s : Mask n) (M : Word n → Word n → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, M x y * ∏ i, atom (s i) (x i) (y i)

private lemma coeff_eq (s : Mask n) (M : Word n → Word n → ℝ) :
    coeff s M = (√2) ^ weight s * (𝔼 z, recover M z * character s z) := by
  have h (x y : Word n) :
      (∏ i, atom (s i) (x i) (y i)) =
        (√2) ^ weight s * character s (word x y) := by
    unfold weight character
    rw [← prod_const, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases hi : s i <;> cases hb : bit (x i) (y i) <;> simp [atom, sign, word, hb]
  unfold coeff recover
  rw [expect_comm]
  simp_rw [expect_mul, mul_expect]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [← expect_product', univ_product_univ]
  let E := Equiv.ofBijective _ (sampleWord_bijective y)
  symm
  refine Fintype.expect_equiv E _ _ ?_
  intro p
  simp only [E, Equiv.ofBijective_apply, h, word_sampleWord]
  ring

private lemma mass_eq (M : Word n → Word n → ℝ) :
    mass (recover M) = ∑ s, |coeff s M| := by
  refine sum_congr rfl fun s _ => ?_
  rw [coeff_eq, abs_mul, abs_of_nonneg (show 0 ≤ (√2 : ℝ) ^ weight s by positivity)]

/-! The three matched projections are the means and the two signed selectors. -/

private abbrev Test := (Fin 4 → ℝ) → ℝ

private def c : Test := fun u => (u 0 + u 1 + u 2 + u 3) / 4
private def h₀ : Test := fun u => (u 0 + u 1 - u 2 - u 3) / 4
private def h₁ : Test := fun u => (u 0 - u 1 + u 2 - u 3) / 4
private def d₀ : Test := fun v => √2 * (v 0 - v 3) / 4
private def d₁ : Test := fun v => √2 * (v 1 - v 2) / 4

private def localCoeff (t : Bool) (u v : Fin 4 → ℝ) : ℝ :=
  𝔼 a, 𝔼 b, u a * v b * atom t a b

private lemma free (u v : Fin 4 → ℝ) :
    localCoeff false u v = c u * c v := by
  simp [localCoeff, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, atom, c]
  ring

private lemma active (u v : Fin 4 → ℝ) :
    localCoeff true u v = h₀ u * d₀ v + h₁ u * d₁ v := by
  simp +decide [localCoeff, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, atom,
    sign, bit, h₀, d₀, h₁, d₁]
  ring

private lemma left_energy (u : Fin 4 → ℝ) :
    (c u)^2 + (h₀ u)^2 + (h₁ u)^2 ≤ 𝔼 a, (u a)^2 := by
  simp only [c, h₀, h₁, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, Fintype.card_fin]
  norm_num
  linarith only [sq_nonneg (u 0 - u 1 - u 2 + u 3)]

private lemma right_energy (v : Fin 4 → ℝ) :
    (c v)^2 + (d₀ v)^2 + (d₁ v)^2 ≤ 𝔼 b, (v b)^2 := by
  simp only [c, d₀, d₁, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four, Fintype.card_fin,
    div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num
  linarith only [sq_nonneg (v 0 - v 1 - v 2 + v 3)]

private def headAt (u : Word (n+1) → ℝ) (x : Word n) (a : Fin 4) : ℝ :=
  u (Fin.cons a x)

private def project (f : Test) (u : Word (n+1) → ℝ) (x : Word n) : ℝ :=
  f (headAt u x)

private lemma mean_cons (f : Word (n+1) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : Word n, 𝔼 a, f (Fin.cons a x) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => Fin 4) _ _ (fun _ => rfl)).symm

private lemma energy_step (f g : Test) (u : Word (n+1) → ℝ)
    (h : ∀ a, (c a)^2 + (f a)^2 + (g a)^2 ≤ 𝔼 i, (a i)^2) :
    energy (project c u) + energy (project f u) + energy (project g u) ≤ energy u := by
  unfold energy
  rw [← expect_add_distrib, ← expect_add_distrib, mean_cons (n := n)]
  exact expect_le_expect fun x _ => h (headAt u x)

def outer (u v : Word n → ℝ) (x y : Word n) := u x * v y

private lemma step (u v : Word (n+1) → ℝ) (t : Bool) (s : Mask n) :
    coeff (Fin.cons t s) (outer u v) =
      coeff s (fun x y => localCoeff t (headAt u x) (headAt v y)) := by
  unfold coeff
  rw [mean_cons (n := n)]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mean_cons (n := n)]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  simp only [localCoeff, expect_mul, outer, headAt, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_assoc]

private lemma branch (u v : Word (n+1) → ℝ) :
    mass (recover (outer u v)) ≤
      mass (recover (outer (project c u) (project c v))) +
      mass (recover (outer (project h₀ u) (project d₀ v))) +
      mass (recover (outer (project h₁ u) (project d₁ v))) := by
  simp only [mass_eq]
  rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp
    (fun s => |coeff s (outer u v)|), Fintype.sum_prod_type, Fintype.sum_bool]
  rw [add_comm, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  change |coeff (Fin.cons false s) (outer u v)| + |coeff (Fin.cons true s) (outer u v)| ≤ _
  rw [step, step]
  conv_rhs => rw [add_assoc]
  simp only [free, active, coeff, add_mul, expect_add_distrib, outer, project]
  exact add_le_add le_rfl (abs_add_le _ _)

private lemma energy_nonneg (u : Word n → ℝ) : 0 ≤ energy u :=
  expect_nonneg fun _ _ => sq_nonneg _

private lemma cs₃ {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    √a * √d + √b * √e + √c * √f ≤ √(a + b + c) * √(d + e + f) := by
  have h₁ : ∀ i : Fin 3, 0 ≤ ![a,b,c] i := by intro i; fin_cases i <;> assumption
  have h₂ : ∀ i : Fin 3, 0 ≤ ![d,e,f] i := by intro i; fin_cases i <;> assumption
  simpa [Fin.sum_univ_three] using Real.sum_sqrt_mul_sqrt_le univ h₁ h₂

/-- The signed recovery bound for one real product at every length. -/
theorem rankOne (u v : Word n → ℝ) :
    mass (recover (outer u v)) ≤ √(energy u) * √(energy v) := by
  induction n with
  | zero =>
    simp [mass_eq, coeff, outer, energy, Real.sqrt_sq_eq_abs, abs_mul]
  | succ n ih =>
    apply (branch u v).trans
    apply (add_le_add (add_le_add (ih _ _) (ih _ _)) (ih _ _)).trans
    apply (cs₃ (energy_nonneg _) (energy_nonneg _) (energy_nonneg _)
      (energy_nonneg _) (energy_nonneg _) (energy_nonneg _)).trans
    exact mul_le_mul (Real.sqrt_le_sqrt (energy_step h₀ h₁ u left_energy))
      (Real.sqrt_le_sqrt (energy_step d₀ d₁ v right_energy))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

variable {ι : Type} [Fintype ι]

/-- The conclusion holds for every finite real factorization, without positivity. -/
theorem recovery (M : Word n → Word n → ℝ) (A B : ι → Word n → ℝ)
    (h : ∀ x y, M x y = ∑ i, A i x * B i y) :
    mass (recover M) ≤ ∑ i, √(energy (A i)) * √(energy (B i)) := by
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => rankOne (A i) (B i)))
  simp only [mass_eq]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  simp only [coeff, h, sum_mul, expect_sum_comm, outer]
  exact abs_sum_le_sum_abs _ _

private lemma unit_energy (A : ι → Word n → ℝ) (h : ∀ x, ∑ i, (A i x)^2 ≤ 1) :
    ∑ i, energy (A i) ≤ 1 := by
  unfold energy
  rw [← expect_sum_comm]
  exact (expect_le_expect (g := fun _ => (1 : ℝ)) fun x _ => h x).trans_eq
    (Fintype.expect_const _)

/-- All entrywise powers of a single unit-ball factorization have cost at most one. -/
theorem moments (M : Word n → Word n → ℝ) (A B : ι → Word n → ℝ)
    (h : ∀ x y, M x y = ∑ i, A i x * B i y)
    (ha : ∀ x, ∑ i, (A i x)^2 ≤ 1) (hb : ∀ y, ∑ i, (B i y)^2 ≤ 1) (k : ℕ) :
    mass (recover (fun x y => M x y ^ k)) ≤ 1 := by
  let lift (U : ι → Word n → ℝ) (t : Fin k → ι) (x : Word n) := ∏ j, U (t j) x
  have hpow (x y : Word n) :
      M x y ^ k = ∑ t, lift A t x * lift B t y := by
    simp only [lift, ← prod_mul_distrib, ← Fintype.prod_sum (fun _ : Fin k => fun i => A i x * B i y),
      prod_const, card_univ, Fintype.card_fin, h]
  have hunit (U : ι → Word n → ℝ) (hu : ∀ x, ∑ i, (U i x)^2 ≤ 1) (x : Word n) :
      ∑ t, (lift U t x)^2 ≤ 1 := by
    simp only [lift, ← prod_pow, ← Fintype.prod_sum (fun _ : Fin k => fun i => (U i x)^2),
      prod_const, card_univ, Fintype.card_fin]
    exact pow_le_one₀ (sum_nonneg fun _ _ => sq_nonneg _) (hu x)
  apply (recovery _ _ _ hpow).trans
  apply (Real.sum_sqrt_mul_sqrt_le univ
    (fun t => energy_nonneg (lift A t)) (fun t => energy_nonneg (lift B t))).trans
  simpa using mul_le_mul (Real.sqrt_le_sqrt (unit_energy (lift A) (hunit A ha)))
    (Real.sqrt_le_sqrt (unit_energy (lift B) (hunit B hb)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end FourBit.Signed

end

/-!
# Balancing a strict sign realization
A compact maximization gives an entrywise second moment of at least the reciprocal
of the factorization dimension. Only rank-one changes of coordinates are needed.
-/

noncomputable section
namespace FourBit.Signed

open Finset
open scoped BigOperators

variable {α ι : Type} [Fintype α] [Fintype ι]

abbrev Frame (α ι : Type) := (α → ι → ℝ) × (α → ι → ℝ)

def score (U : Frame α ι) (x y : α) : ℝ := U.1 x ⬝ᵥ U.2 y

def unitFrame (U : Frame α ι) : Prop :=
  (∀ x, U.1 x ⬝ᵥ U.1 x = 1) ∧ (∀ y, U.2 y ⬝ᵥ U.2 y = 1)

private def feasible (U : Frame α ι) : Set (Frame α ι) :=
  {V | unitFrame V ∧ ∀ x y, 0 ≤ score U x y * score V x y}

private def objective (U : Frame α ι) : ℝ :=
  ∏ x, ∏ y, (score U x y)^2

private lemma bounds {u : ι → ℝ} (h : u ⬝ᵥ u = 1) (i : ι) : |u i| ≤ 1 := by
  have hi : (u i)^2 ≤ 1 := by
    rw [← h, dotProduct]
    simpa only [sq] using single_le_sum (f := fun j => u j * u j)
      (fun j _ => mul_self_nonneg _) (mem_univ i)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

omit [Fintype α] in
private lemma compact (U : Frame α ι) : IsCompact (feasible U) := by
  let b : Frame α ι := (fun _ _ => 1, fun _ _ => 1)
  refine (isCompact_Icc (a := -b) (b := b)).of_isClosed_subset ?_ ?_
  · unfold feasible unitFrame score
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact ((isClosed_iInter fun _ => isClosed_eq (by unfold dotProduct; fun_prop) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by unfold dotProduct; fun_prop))
  · intro V h
    exact ⟨⟨fun x i => (abs_le.mp (bounds (h.1.1 x) i)).1,
      fun x i => (abs_le.mp (bounds (h.1.2 x) i)).1⟩,
      ⟨fun x i => (abs_le.mp (bounds (h.1.1 x) i)).2,
      fun x i => (abs_le.mp (bounds (h.1.2 x) i)).2⟩⟩

private lemma strict {U V : Frame α ι} (h : V ∈ feasible U)
    (hp : 0 < objective V) (x y : α) : 0 < score U x y * score V x y ∨ score U x y = 0 := by
  have hv : score V x y ≠ 0 := by
    intro hz
    apply hp.ne'
    exact prod_eq_zero (mem_univ x) (prod_eq_zero (mem_univ y) (by simp [hz]))
  rcases (h.2 x y).eq_or_lt with he|hl
  · exact Or.inr ((mul_eq_zero.mp he.symm).resolve_right hv)
  · exact Or.inl hl

private def normalize (u : ι → ℝ) := (√(u ⬝ᵥ u))⁻¹ • u

private lemma normalized {u : ι → ℝ} (hu : 0 < u ⬝ᵥ u) :
    normalize u ⬝ᵥ normalize u = 1 := by
  simp only [normalize, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hu.le]
  exact inv_mul_cancel₀ hu.ne'

private lemma product_bound (a : α → ℝ) (h : ∀ i, 0 ≤ a i) :
    (∏ i, a i) ≤ Real.exp (∑ i, (a i - 1)) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => h i) (fun i _ => by simpa using Real.add_one_le_exp (a i - 1))

private lemma product_sum [Nonempty α] (a b : α → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (h : 1 ≤ ∏ x, ∏ y, a x * b y) :
    0 ≤ (∑ x, (a x - 1)) + ∑ y, (b y - 1) := by
  have h' : 1 ≤ ((∏ x, a x) * ∏ y, b y) ^ Fintype.card α := by
    simpa only [prod_mul_distrib, prod_const, card_univ, prod_pow, mul_pow] using h
  have h'' : 1 ≤ (∏ x, a x) * ∏ y, b y := by
    by_contra! hlt
    exact (pow_lt_one₀ (mul_nonneg (prod_nonneg fun i _ => ha i) (prod_nonneg fun i _ => hb i))
      hlt Fintype.card_pos.ne').not_ge h'
  rw [← Real.one_le_exp_iff, Real.exp_add]
  exact h''.trans (mul_le_mul (product_bound a ha) (product_bound b hb)
    (prod_nonneg fun i _ => hb i) (Real.exp_nonneg _))

private lemma cs (u v : ι → ℝ) : (u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [sq, dotProduct] using sum_mul_sq_le_sq_mul_sq univ u v

private lemma diag_nonneg (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  sum_nonneg fun _ _ => mul_self_nonneg _

variable [Nonempty α]

private lemma minimal {U V : Frame α ι} (hv : V ∈ feasible U)
    (hm : IsMaxOn objective (feasible U) V) (hp : 0 < objective V)
    (hs : ∀ x y, score V x y ≠ 0)
    (W : Frame α ι) (he : ∀ x y, score W x y = score V x y) :
    0 ≤ (∑ x, (W.1 x ⬝ᵥ W.1 x - 1)) + ∑ y, (W.2 y ⬝ᵥ W.2 y - 1) := by
  let a := fun x => W.1 x ⬝ᵥ W.1 x
  let b := fun x => W.2 x ⬝ᵥ W.2 x
  have hab (x) : 0 < a x * b x := by
    have h : 0 < (score W x x)^2 := sq_pos_of_ne_zero (by rw [he]; exact hs x x)
    exact h.trans_le (cs _ _)
  have ha (x) : 0 < a x := pos_of_mul_pos_left (hab x) (diag_nonneg _)
  have hb (x) : 0 < b x := pos_of_mul_pos_right (hab x) (diag_nonneg _)
  let N : Frame α ι := (fun x => normalize (W.1 x), fun y => normalize (W.2 y))
  have hscore (x y) : score N x y = (√(a x))⁻¹ * ((√(b y))⁻¹ * score V x y) := by
    rw [← he]
    simp only [score, N, normalize, a, b, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hn : N ∈ feasible U := by
    refine ⟨⟨fun x => normalized (ha x), fun y => normalized (hb y)⟩, fun x y => ?_⟩
    rw [hscore, mul_left_comm, mul_left_comm (score U x y)]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hv.2 x y))
  have raw (x y) : (score V x y)^2 = (score N x y)^2 * (a x * b y) := by
    rw [hscore, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (ha x).le, Real.sq_sqrt (hb y).le]
    have hx := (ha x).ne'
    have hy := (hb y).ne'
    field_simp
  have hh : objective V = objective N * ∏ x, ∏ y, a x * b y := by
    unfold objective
    simp_rw [raw, prod_mul_distrib]
  apply product_sum a b (fun x => (ha x).le) (fun y => (hb y).le)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one]
  exact hh.le.trans (mul_le_mul_of_nonneg_right (hm hn)
    (prod_nonneg fun x _ => prod_nonneg fun y _ => mul_nonneg (ha x).le (hb y).le))

private def stretch (w : ι → ℝ) (t : ℝ) (v : ι → ℝ) :=
  v + ((t-1) * (v ⬝ᵥ w)) • w

private lemma stretch_dot {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) (u v : ι → ℝ) (t : ℝ) (ht : 0 < t) :
    stretch w t⁻¹ u ⬝ᵥ stretch w t v = u ⬝ᵥ v := by
  simp only [stretch, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hw, dotProduct_comm w v]
  field_simp
  ring

private lemma stretch_norm {w u : ι → ℝ} (hw : w ⬝ᵥ w = 1) (hu : u ⬝ᵥ u = 1) (t : ℝ) :
    stretch w t u ⬝ᵥ stretch w t u - 1 = (t^2 - 1) * (u ⬝ᵥ w)^2 := by
  simp only [stretch, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hw, hu, dotProduct_comm w u]
  ring

private lemma balance_scalar (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ (t⁻¹ ^ 2 - 1) * a + (t ^ 2 - 1) * b) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := ε / (b + 1)
  have hd : 0 < d := by unfold d; positivity
  have hs : 0 < 1 + d := by positivity
  have h' := h (√(1 + d)) (Real.sqrt_pos_of_pos hs)
  rw [inv_pow, Real.sq_sqrt hs.le] at h'
  have h'' : a ≤ (1 + d) * b := by
    apply le_of_mul_le_mul_left _ hd
    field_simp at h'
    linarith
  have he : d * (b + 1) = ε := by unfold d; field_simp
  linarith

private lemma balance {U V : Frame α ι} (hv : V ∈ feasible U)
    (hm : IsMaxOn objective (feasible U) V) (hp : 0 < objective V)
    (hs : ∀ x y, score V x y ≠ 0) {w : ι → ℝ} (hw : w ⬝ᵥ w = 1) :
    ∑ x, (V.1 x ⬝ᵥ w)^2 ≤ ∑ y, (V.2 y ⬝ᵥ w)^2 := by
  apply balance_scalar _ _ (sum_nonneg fun _ _ => sq_nonneg _)
  intro t ht
  let W : Frame α ι := (fun x => stretch w t⁻¹ (V.1 x), fun y => stretch w t (V.2 y))
  have hr := minimal hv hm hp hs W (fun x y => stretch_dot hw _ _ t ht)
  simpa only [W, stretch_norm hw (hv.1.1 _), stretch_norm hw (hv.1.2 _),
    ← mul_sum] using hr

omit [Nonempty α] in
private lemma transpose (A : α → ι → ℝ) :
    (∑ x, ∑ y, (A x ⬝ᵥ A y)^2) = ∑ i, ∑ j, (∑ x, A x i * A x j)^2 := by
  have exch (f : α → α → ι → ι → ℝ) :
      (∑ x, ∑ y, ∑ i, ∑ j, f x y i j) = ∑ i, ∑ j, ∑ x, ∑ y, f x y i j := by
    have h := sum_comm (s := (univ : Finset (α × α))) (t := (univ : Finset (ι × ι)))
      (f := fun x i => f x.1 x.2 i.1 i.2)
    simpa only [Fintype.sum_prod_type] using h
  simp only [dotProduct, sq, sum_mul_sum]
  rw [exch]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

omit [Nonempty α] in
private lemma welch (A : α → ι → ℝ) (hu : ∀ x, A x ⬝ᵥ A x = 1) :
    (Fintype.card α : ℝ)^2 ≤ (Fintype.card ι : ℝ) * ∑ x, ∑ y, (A x ⬝ᵥ A y)^2 := by
  rw [transpose]
  have trace : (∑ i, ∑ x, A x i * A x i) = (Fintype.card α : ℝ) := by
    rw [sum_comm]
    change (∑ x, A x ⬝ᵥ A x) = _
    simp [hu]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ))
    (fun i => ∑ x, A x i * A x i)
  simp only [one_mul, trace, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity))
  exact single_le_sum (f := fun j => (∑ x, A x i * A x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

/-- Normalize a unit realization of a strict sign completion while retaining its dimension. -/
theorem normalizeSigns (U : Frame α ι) (hu : unitFrame U) (hs : ∀ x y, score U x y ≠ 0) :
    ∃ V : Frame α ι, unitFrame V ∧ (∀ x y, 0 < score U x y * score V x y) ∧
      (Fintype.card α : ℝ)^2 ≤ (Fintype.card ι : ℝ) * ∑ x, ∑ y, (score V x y)^2 := by
  have h0 : U ∈ feasible U := ⟨hu, fun _ _ => mul_self_nonneg _⟩
  have hc : Continuous (objective (α := α) (ι := ι)) := by
    unfold objective score dotProduct
    fun_prop
  obtain ⟨V,hv,hm⟩ := (compact U).exists_isMaxOn ⟨U,h0⟩ hc.continuousOn
  have hp : 0 < objective V := lt_of_lt_of_le
    (prod_pos fun x _ => prod_pos fun y _ => sq_pos_of_ne_zero (hs x y)) (hm h0)
  have hstrict (x y) := (strict hv hp x y).resolve_right (hs x y)
  have hne (x y) : score V x y ≠ 0 := right_ne_zero_of_mul (hstrict x y).ne'
  refine ⟨V,hv.1,hstrict,(welch V.1 hv.1.1).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
  simpa only [score, dotProduct_comm _ (V.1 x)] using balance hv hm hp hne (hv.1.1 x)


open Filter Topology

private lemma eventually_shift {a b c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * (b + c*t) ≠ 0 ∧
      (a ≠ 0 → 0 < a * (a + t * (b + c*t))) := by
  by_cases ha : a = 0
  · have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), b + c*t ≠ 0 := by
      by_cases hb : b = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simp [hb, hc, (show 0 < t from ht).ne']
      · have H : ContinuousWithinAt (fun t => b + c*t) (Set.Ioi 0) 0 :=
          (by fun_prop : Continuous (fun t => b + c*t)).continuousWithinAt
        exact H.eventually_ne (by simpa)
    filter_upwards [h, self_mem_nhdsWithin] with t ht ht'
    simp [ha, ht, (show 0 < t from ht').ne']
  · have H : ContinuousWithinAt (fun t => a * (a + t * (b + c*t))) (Set.Ioi 0) 0 :=
      (by fun_prop : Continuous (fun t => a * (a + t * (b + c*t)))).continuousWithinAt
    have H' := H.eventually (lt_mem_nhds (a := 0) (by simpa using mul_self_pos.mpr ha))
    filter_upwards [H'] with t ht
    exact ⟨right_ne_zero_of_mul (ne_of_gt ht), fun _ => ht⟩

variable [Nonempty ι]

omit [Nonempty α] in
private lemma complete (U : Frame α ι) :
    ∃ V : Frame α ι, unitFrame V ∧ (∀ x y, score V x y ≠ 0) ∧
      ∀ x y, score U x y ≠ 0 → 0 < score U x y * score V x y := by
  let w : ι → ℝ := fun _ => 1
  have hw : w ⬝ᵥ w ≠ 0 := by simp [w, dotProduct, Fintype.card_ne_zero]
  let P : ℝ → Frame α ι := fun t => (fun x => U.1 x + t • w, fun y => U.2 y + t • w)
  have hxy (x y : α) : ∀ᶠ t in 𝓝[>] (0 : ℝ), score (P t) x y ≠ 0 ∧
      (score U x y ≠ 0 → 0 < score U x y * score (P t) x y) := by
    have h (t) : score (P t) x y = score U x y +
        t * ((U.1 x ⬝ᵥ w + w ⬝ᵥ U.2 y) + (w ⬝ᵥ w)*t) := by
      simp only [score, P, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
    simp_rw [h]
    exact eventually_shift hw
  obtain ⟨t,ht⟩ := (eventually_all.mpr (fun x => eventually_all.mpr (hxy x))).exists
  let a := fun x => (P t).1 x ⬝ᵥ (P t).1 x
  let b := fun x => (P t).2 x ⬝ᵥ (P t).2 x
  have hab (x) : 0 < a x * b x := (sq_pos_of_ne_zero (ht x x).1).trans_le (cs _ _)
  have ha (x) : 0 < a x := pos_of_mul_pos_left (hab x) (diag_nonneg _)
  have hb (x) : 0 < b x := pos_of_mul_pos_right (hab x) (diag_nonneg _)
  let N : Frame α ι := (fun x => normalize ((P t).1 x), fun y => normalize ((P t).2 y))
  have hn (x y) : score N x y = (√(a x))⁻¹ * ((√(b y))⁻¹ * score (P t) x y) := by
    simp only [score, N, normalize, a, b, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  refine ⟨N, ⟨fun x => normalized (ha x), fun y => normalized (hb y)⟩, ?_, ?_⟩
  · intro x y
    rw [hn]
    exact mul_ne_zero (inv_ne_zero (Real.sqrt_pos_of_pos (ha x)).ne')
      (mul_ne_zero (inv_ne_zero (Real.sqrt_pos_of_pos (hb y)).ne') (ht x y).1)
  · intro x y hx
    rw [hn, mul_left_comm, mul_left_comm (score U x y)]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos_of_pos (ha x)))
      (mul_pos (inv_pos.mpr (Real.sqrt_pos_of_pos (hb y))) ((ht x y).2 hx))


private lemma positive_trans {a b c : ℝ} (hab : 0 < a*b) (hbc : 0 < b*c) : 0 < a*c := by
  have h := mul_pos hab hbc
  rw [show a*b*(b*c) = (a*c)*(b*b) by ring] at h
  exact pos_of_mul_pos_left h (mul_self_nonneg _)

variable {n : ℕ}

theorem mean_recover (M : Word n → Word n → ℝ) :
    (𝔼 z, recover M z) = 𝔼 x, 𝔼 y, M x y := by
  unfold recover
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [← expect_product', univ_product_univ]
  exact Fintype.expect_equiv (Equiv.ofBijective _ (SOSLift.Gadget.sampleWord_bijective y)) _ _
    (fun _ => rfl)


/-- Normalize a sign realization on any finite square alphabet. Padding a
rectangular alphabet with repeated copies preserves the dimension of its frame. -/
theorem balancedFrame (U : Frame α ι) :
    ∃ V : Frame α ι, unitFrame V ∧
      (∀ x y, score U x y ≠ 0 → 0 < score U x y * score V x y) ∧
      (∀ x y, |score V x y| ≤ 1) ∧
      (1 ≤ (Fintype.card ι : ℝ) * 𝔼 x, 𝔼 y, (score V x y)^2) := by
  obtain ⟨W, hw, hne, hstrict⟩ := complete U
  obtain ⟨V, hv, hp, ht⟩ := normalizeSigns W hw hne
  refine ⟨V, hv, fun x y h => positive_trans (hstrict x y h) (hp x y), ?_, ?_⟩
  · intro x y
    have h := cs (V.1 x) (V.2 y)
    rw [hv.1 x, hv.2 y, one_mul] at h
    unfold score
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · have hpos : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, ← sum_mul]
    field_simp
    linarith

/-- Recover all moments with one strict sign realization of the original dimension.
Only entries on which the supplied score is nonzero impose a sign constraint. -/
theorem signedRecovery (U : Frame (Word n) ι) :
    ∃ V : Frame (Word n) ι, unitFrame V ∧
      (∀ x y, score U x y ≠ 0 → 0 < score U x y * score V x y) ∧
      (∀ x y, |score V x y| ≤ 1) ∧
      (1 ≤ (Fintype.card ι : ℝ) * 𝔼 z, recover (fun x y => (score V x y)^2) z) ∧
      ∀ k : ℕ, mass (recover (fun x y => (score V x y)^k)) ≤ 1 := by
  obtain ⟨V, hv, hs, hb, ht⟩ := balancedFrame U
  refine ⟨V, hv, hs, hb, ?_, ?_⟩
  · rwa [mean_recover]
  · intro k
    refine moments _ (fun i x => V.1 x i) (fun i y => V.2 y i)
      (fun _ _ => rfl) ?_ ?_ k
    · intro x
      simpa only [sq, dotProduct] using (hv.1 x).le
    · intro y
      simpa only [sq, dotProduct] using (hv.2 y).le

end FourBit.Signed

namespace FourBit.Signed
open Finset SOSLift.Gadget
open scoped BigOperators

variable {ι : Type} [Fintype ι] [Nonempty ι] {n : ℕ}

lemma compare_sign {f a b : ℝ} (hf : f = 1 ∨ f = -1) (ha : 0 < f*a)
    (hb : 0 < a*b) (hc : |b| ≤ 1) : b^2 ≤ f*b := by
  have hp := positive_trans ha hb
  rcases hf with rfl | rfl
  · rw [one_mul] at hp ⊢
    nlinarith [(abs_le.mp hc).2]
  · nlinarith [(abs_le.mp hc).1]

/-- Zero is the unpromised symbol. Recover a pair of tests from any strict
realization in a nonempty finite dimension. -/
theorem twoMoments (f : Mask n → ℝ) (hf : ∀ z, f z ≠ 0 → f z = 1 ∨ f z = -1)
    (U : Frame (Word n) ι)
    (h : ∀ x y, f (word x y) ≠ 0 → 0 < f (word x y) * score U x y) :
    ∃ P Q : Mask n → ℝ, mass P ≤ 1 ∧ mass Q ≤ 1 ∧
      (1 ≤ (Fintype.card ι : ℝ) * 𝔼 z, Q z) ∧
      (∀ z, 0 ≤ Q z) ∧ ∀ z, f z ≠ 0 → Q z ≤ f z * P z := by
  obtain ⟨V, _, hs, hb, hm, he⟩ := signedRecovery U
  refine ⟨recover (score V), recover (fun x y => (score V x y)^2),
    by simpa using he 1, he 2, hm, ?_, ?_⟩
  · exact fun _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  intro z hz
  unfold recover
  simp only [mul_expect]
  refine expect_le_expect fun y _ => expect_le_expect fun e _ => ?_
  have ha : 0 < f z * score U (sampleWord y z e) y := by
    simpa only [word_sampleWord] using h (sampleWord y z e) y (by rwa [word_sampleWord])
  exact compare_sign (hf z hz) ha (hs _ _ (right_ne_zero_of_mul ha.ne')) (hb _ _)

end FourBit.Signed

end
noncomputable section

namespace FourBit.Signed
open Finset SOSLift.Gadget
open scoped BigOperators

variable {ι : Type} [Fintype ι] [Nonempty ι] {n : ℕ}

lemma character_sign (s z : Mask n) : character s z = 1 ∨ character s z = -1 := by
  have h : |character s z| = 1 := by
    unfold character
    rw [Finset.abs_prod]
    apply prod_eq_one
    intro i _
    split_ifs <;> simp
  exact abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h

/-- A realization of parity on the selected coordinates has dimension
at least (√2) to the number of selected coordinates. -/
theorem parity (s : Mask n) (U : Frame (Word n) ι)
    (h : ∀ x y, 0 < character s (word x y) * score U x y) :
    (√2 : ℝ) ^ weight s ≤ Fintype.card ι := by
  obtain ⟨P,Q,hP,_,hQ,_,hs⟩ := twoMoments (character s)
    (fun z _ => character_sign s z) U (fun x y _ => h x y)
  have hb : (√2 : ℝ)^weight s * |𝔼 z, P z * character s z| ≤ 1 := by
    refine le_trans ?_ hP
    unfold mass
    exact single_le_sum (f := fun t => (√2 : ℝ)^weight t * |𝔼 z, P z * character t z|)
      (fun _ _ => by positivity) (mem_univ s)
  have ha : (𝔼 z, Q z) ≤ |𝔼 z, P z * character s z| := by
    apply le_trans _ (le_abs_self _)
    refine expect_le_expect fun z _ => ?_
    rw [mul_comm]
    exact hs z (by rcases character_sign s z with hz|hz <;> simp [hz])
  calc
    _ = (√2 : ℝ)^weight s * 1 := (mul_one _).symm
    _ ≤ (√2 : ℝ)^weight s * ((Fintype.card ι : ℝ) * 𝔼 z, Q z) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    _ = (Fintype.card ι : ℝ) * ((√2 : ℝ)^weight s * 𝔼 z, Q z) := mul_left_comm _ _ _
    _ ≤ (Fintype.card ι : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ha (by positivity)).trans hb)
        (by positivity)
    _ = _ := mul_one _

end FourBit.Signed
end
