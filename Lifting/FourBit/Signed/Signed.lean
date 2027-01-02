module

public import Lifting.FourBit.Selector
public import Lifting.Balanced.Fiber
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
Both selectors use the balanced spectral estimate. Conversion between the
two character conventions preserves absolute Fourier coefficients. The
four-bit gain is √2 and the nine-address gain is 3.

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
section
variable {n : ℕ}

/-- Uniform conditional expectation, via the bijective sampler on each fiber. -/
def recover (M : Word n → Word n → ℝ) : Mask n → ℝ :=
  SOSLift.fiber M

def character (s z : Mask n) : ℝ :=
  ∏ i, if s i then (if z i then (1 : ℝ) else -1) else 1

def weight (s : Mask n) : ℕ := (univ.filter fun i => s i).card

/-- Uniform Fourier coefficient of a function on the logical cube. -/
def fourier (f : Mask n → ℝ) (s : Mask n) := 𝔼 z, f z * character s z

/-- Fourier mass with gain `γ` in each active coordinate. At `√2` this is `mass`. -/
def weightedMass (γ : ℝ) (P : Mask n → ℝ) : ℝ :=
  ∑ s, γ ^ weight s * |fourier P s|

/-- Weighted Fourier ℓ₁ norm on the logical cube. -/
def mass (P : Mask n → ℝ) : ℝ := weightedMass (√2) P

/-- The signed convention assigns +1 to true. The balanced convention assigns
−1, introducing one minus sign for each selected coordinate. -/
theorem character_eq (s z : Mask n) :
    character s z = (-1 : ℝ) ^ weight s * Balanced.chi (Balanced.Signed.mask n s) z := by
  unfold character weight Balanced.chi
  rw [← prod_const]
  change _ = _ * ∏ i ∈ univ.filter (fun i => s i), Balanced.sgn (z i)
  rw [← prod_mul_distrib, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases s i <;> cases z i <;> simp [Balanced.sgn]

theorem fourier_eq (f : Mask n → ℝ) (s : Mask n) :
    fourier f s = (-1 : ℝ) ^ weight s * Balanced.fourier f (Balanced.Signed.mask n s) := by
  simp only [fourier, character_eq, Balanced.fourier, mul_left_comm (f _), mul_expect]

theorem weightedMass_eq (l : ℝ) (f : Mask n → ℝ) :
    weightedMass l f = Balanced.weightedMass l f := by
  rw [Balanced.weightedMass, ← (Balanced.Signed.mask n).sum_comp]
  refine sum_congr rfl fun s _ => ?_
  rw [fourier_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rfl

/-- The four-bit selector attains gain √2 by its one-coordinate variance bound. -/
theorem selector_spectral : Balanced.Spectral SOSLift.selector (√2) := by
  intro v
  have he (a b : Fin 4) : SOSLift.selector.g a b = -sign b a := by
    fin_cases a <;> fin_cases b <;> norm_num [SOSLift.selector, Balanced.sgn, bit, sign]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat,
    he, neg_mul, sum_neg_distrib, neg_div, mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    ← mul_sum]
  have h := variance_bound v
  unfold transfer at h
  linarith

/-- Squared norm for the uniform law. -/
def energy (u : Word n → ℝ) : ℝ := 𝔼 x, (u x)^2

def outer (u v : Word n → ℝ) (x y : Word n) := u x * v y

private theorem mass_recover (M : Word n → Word n → ℝ) :
    mass (recover M) = Balanced.weightedMass (√2) (Balanced.profile SOSLift.selector M) := by
  rw [mass, weightedMass_eq, SOSLift.profile_eq_fiber]
  rfl

/-- The signed recovery bound for one real product at every length. -/
theorem rankOne (u v : Word n → ℝ) :
    mass (recover (outer u v)) ≤ √(energy u) * √(energy v) := by
  rw [mass_recover]
  exact Balanced.Signed.rankOne (by positivity) selector_spectral u v

variable {ι : Type} [Fintype ι]

/-- The conclusion holds for every finite real factorization, without positivity. -/
theorem recovery (M : Word n → Word n → ℝ) (A B : ι → Word n → ℝ)
    (h : ∀ x y, M x y = ∑ i, A i x * B i y) :
    mass (recover M) ≤ ∑ i, √(energy (A i)) * √(energy (B i)) := by
  rw [mass_recover]
  exact Balanced.Signed.recovery (by positivity) selector_spectral M A B h

/-- All entrywise powers of a single unit-ball factorization have cost at most one. -/
theorem moments (M : Word n → Word n → ℝ) (A B : ι → Word n → ℝ)
    (h : ∀ x y, M x y = ∑ i, A i x * B i y)
    (ha : ∀ x, ∑ i, (A i x)^2 ≤ 1) (hb : ∀ y, ∑ i, (B i y)^2 ≤ 1) (k : ℕ) :
    mass (recover (fun x y => M x y ^ k)) ≤ 1 := by
  rw [mass_recover]
  exact Balanced.Signed.moments (by positivity) selector_spectral M A B h ha hb k

end

/-!
## Balancing a strict sign realization
A compact maximization gives an entrywise second moment of at least the reciprocal
of the factorization dimension. Only rank-one changes of coordinates are needed.
-/

section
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

private theorem profile_mean {X : Type} [Fintype X] (G : Balanced.Gadget X X)
    (M : (Fin n → X) → (Fin n → X) → ℝ) :
    (𝔼 z, Balanced.profile G M z) = 𝔼 x, 𝔼 y, M x y := by
  simpa [Balanced.fourier, Balanced.chi] using Balanced.Signed.fourier_profile G M ∅

theorem mean_recover (M : Word n → Word n → ℝ) :
    (𝔼 z, recover M z) = 𝔼 x, 𝔼 y, M x y := by
  simpa only [SOSLift.profile_eq_fiber, recover] using profile_mean SOSLift.selector M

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

/-- A single sign-preserving frame recovers all moments at the spectral gain. -/
theorem frameRecovery {X : Type} [Fintype X] [Nonempty X] {G : Balanced.Gadget X X}
    {l : ℝ} (hl : 0 ≤ l) (hG : Balanced.Spectral G l) (U : Frame (Fin n → X) ι) :
    ∃ V : Frame (Fin n → X) ι, unitFrame V ∧
      (∀ x y, score U x y ≠ 0 → 0 < score U x y * score V x y) ∧
      (∀ x y, |score V x y| ≤ 1) ∧
      (1 ≤ (Fintype.card ι : ℝ) * 𝔼 z, Balanced.profile G (fun x y => (score V x y)^2) z) ∧
      ∀ k : ℕ, weightedMass l (Balanced.profile G (fun x y => (score V x y)^k)) ≤ 1 := by
  obtain ⟨V, hv, hs, hb, ht⟩ := balancedFrame U
  refine ⟨V, hv, hs, hb, by rwa [profile_mean], fun k => ?_⟩
  rw [weightedMass_eq]
  refine Balanced.Signed.moments hl hG _ (fun i x => V.1 x i) (fun i y => V.2 y i)
    (fun _ _ => rfl) ?_ ?_ k
  · intro x
    simpa only [sq, dotProduct] using (hv.1 x).le
  · intro y
    simpa only [sq, dotProduct] using (hv.2 y).le

/-- Recover all moments with one strict sign realization of the original dimension.
Only entries on which the supplied score is nonzero impose a sign constraint. -/
theorem signedRecovery (U : Frame (Word n) ι) :
    ∃ V : Frame (Word n) ι, unitFrame V ∧
      (∀ x y, score U x y ≠ 0 → 0 < score U x y * score V x y) ∧
      (∀ x y, |score V x y| ≤ 1) ∧
      (1 ≤ (Fintype.card ι : ℝ) * 𝔼 z, recover (fun x y => (score V x y)^2) z) ∧
      ∀ k : ℕ, mass (recover (fun x y => (score V x y)^k)) ≤ 1 := by
  simpa only [SOSLift.profile_eq_fiber, recover, mass] using frameRecovery (by positivity) selector_spectral U

end

variable {ι : Type} [Fintype ι] [Nonempty ι] {n : ℕ}

lemma compare_sign {f a b : ℝ} (hf : f = 1 ∨ f = -1) (ha : 0 < f*a)
    (hb : 0 < a*b) (hc : |b| ≤ 1) : b^2 ≤ f*b := by
  have hp := positive_trans ha hb
  rcases hf with rfl | rfl
  · rw [one_mul] at hp ⊢
    nlinarith [(abs_le.mp hc).2]
  · nlinarith [(abs_le.mp hc).1]

/-- Recover the first two moments on the prescribed fibers of a balanced gadget. -/
theorem framePair {X : Type} [Fintype X] [Nonempty X] {G : Balanced.Gadget X X}
    {l : ℝ} (hl : 0 ≤ l) (hG : Balanced.Spectral G l)
    (g : X → X → Bool) (hg : ∀ a b, G.g a b = Balanced.sgn (g a b))
    (f : Mask n → ℝ) (hf : ∀ z, f z ≠ 0 → f z = 1 ∨ f z = -1)
    (U : Frame (Fin n → X) ι)
    (h : ∀ x y, f (fun i => g (x i) (y i)) ≠ 0 →
      0 < f (fun i => g (x i) (y i)) * score U x y) :
    ∃ P Q : Mask n → ℝ, weightedMass l P ≤ 1 ∧ weightedMass l Q ≤ 1 ∧
      (1 ≤ (Fintype.card ι : ℝ) * 𝔼 z, Q z) ∧
      (∀ z, 0 ≤ Q z) ∧ ∀ z, f z ≠ 0 → Q z ≤ f z * P z := by
  obtain ⟨V, _, hs, hb, hm, he⟩ := frameRecovery hl hG U
  refine ⟨Balanced.profile G (score V), Balanced.profile G (fun x y => (score V x y)^2),
    by simpa using he 1, he 2, hm, ?_, ?_⟩
  · intro z
    rw [Balanced.profile_eq_fiber]
    exact expect_nonneg fun _ _ => sq_nonneg _
  intro z hz
  rw [Balanced.profile_eq_fiber, Balanced.profile_eq_fiber, mul_expect]
  refine expect_le_expect fun p hp => ?_
  have heq : (fun i => g (p.1 i) (p.2 i)) = z := by
    funext i
    have inj : Function.Injective Balanced.sgn := by
      intro a b
      cases a <;> cases b <;> norm_num [Balanced.sgn]
    exact inj ((hg _ _).symm.trans ((mem_filter.mp hp).2 i))
  have ha : 0 < f z * score U p.1 p.2 := by
    rw [← heq] at hz ⊢
    exact h _ _ hz
  exact compare_sign (hf z hz) ha (hs _ _ (right_ne_zero_of_mul ha.ne')) (hb _ _)

/-- Zero is the unpromised symbol. Recover a pair of tests from any strict
realization in a nonempty finite dimension. -/
theorem twoMoments (f : Mask n → ℝ) (hf : ∀ z, f z ≠ 0 → f z = 1 ∨ f z = -1)
    (U : Frame (Word n) ι)
    (h : ∀ x y, f (word x y) ≠ 0 → 0 < f (word x y) * score U x y) :
    ∃ P Q : Mask n → ℝ, mass P ≤ 1 ∧ mass Q ≤ 1 ∧
      (1 ≤ (Fintype.card ι : ℝ) * 𝔼 z, Q z) ∧
      (∀ z, 0 ≤ Q z) ∧ ∀ z, f z ≠ 0 → Q z ≤ f z * P z :=
  framePair (by positivity) selector_spectral bit (fun _ _ => rfl) f hf U h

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
