module

public import Lifting.Balanced.Smooth.Degree
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Projecting a positive semidefinite matrix square

Finite-dimensional estimates for Section 5. We use the actual Euclidean operator norm,
and write the squared Frobenius norm as a sum over all matrix entries.
-/

open scoped MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset
noncomputable section
namespace SmoothLift.Projection

variable {ι J Ω : Type*} [Fintype ι] [Fintype J] [Fintype Ω]

def frobSq (A : Matrix J ι ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

lemma frobSq_nonneg (A : Matrix J ι ℝ) : 0 ≤ frobSq A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma trace_gram (A : Matrix J ι ℝ) : (Aᴴ * A).trace = frobSq A := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial,
    frobSq, sq]
  exact sum_comm

variable [DecidableEq ι]

lemma square_op_le (A : Matrix J ι ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : ι → ℝ, ∑ j, (A *ᵥ x) j ^ 2 ≤ B * ∑ i, x i ^ 2) :
    ‖A‖^2 ≤ B := by
  have hn : ‖A‖ ≤ Real.sqrt B := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => ?_)
    change ‖toEuclideanLin A x‖ ≤ _
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hB,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact h x
  exact ((sq_le_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mpr hn).trans_eq (Real.sq_sqrt hB)

lemma op_sq_le_frobSq (A : Matrix J ι ℝ) : ‖A‖^2 ≤ frobSq A := by
  apply square_op_le A (frobSq_nonneg _)
  intro x
  rw [frobSq, Finset.sum_mul]
  exact sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq univ (A j) x

lemma op_le_of_psd_le_scalar {A : Matrix ι ι ℝ} {B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ≤ B • (1 : Matrix ι ι ℝ)) :
    ‖A‖ ≤ B := by
  obtain ⟨V,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  rw [star_eq_conjTranspose, l2_opNorm_conjTranspose_mul_self, ← sq]
  apply square_op_le V hB
  intro x
  have hx := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x
  rw [star_eq_conjTranspose, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose,
    star_star] at hx
  simpa only [star_trivial, smul_eq_mul, dotProduct, sq] using sub_nonneg.mp hx

variable [DecidableEq J]

lemma gram_difference (A B : Matrix J ι ℝ) :
    ‖Aᴴ * A - Bᴴ * B‖ ≤ ‖A‖ * ‖A - B‖ + ‖B‖ * ‖A - B‖ := by
  have eq : Aᴴ * A - Bᴴ * B = Aᴴ * (A-B) + (A-B)ᴴ * B := by
    rw [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [eq]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simpa only [l2_opNorm_conjTranspose] using l2_opNorm_mul Aᴴ (A-B)
  · simpa only [l2_opNorm_conjTranspose, mul_comm] using l2_opNorm_mul (A-B)ᴴ B

omit [DecidableEq ι] [Fintype ι] in
lemma mono_smul_psd {A B : Matrix ι ι ℝ} (h : A ≤ B) {x : ℝ} (hx : 0 ≤ x) :
    x • A ≤ x • B := by
  rw [Matrix.le_iff, ← smul_sub]
  exact (Matrix.le_iff.mp h).smul hx

omit [DecidableEq J] in
lemma mass_bound {A : Matrix J ι ℝ} {u : ℝ} (h : Aᴴ * A ≤ u • (1 : Matrix ι ι ℝ)) :
    frobSq A ≤ (Fintype.card ι : ℝ) * u := by
  have hs := (Matrix.le_iff.mp h).trace_nonneg
  rw [trace_sub, trace_smul, trace_one, trace_gram, smul_eq_mul, mul_comm] at hs
  exact sub_nonneg.mp hs

omit [DecidableEq J] in
lemma floor_error {S : Matrix ι ι ℝ} {A : Matrix J ι ℝ} {η δ : ℝ}
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hS : S ≤ 1)
    (hU : Aᴴ * A ≤ S + η • (1 : Matrix ι ι ℝ))
    (hδU : S + η • (1 : Matrix ι ι ℝ) - Aᴴ * A ≤ δ • (S + η • (1 : Matrix ι ι ℝ))) :
    ‖S - Aᴴ * A‖ ≤ η + (1 + η) * δ := by
  let I : Matrix ι ι ℝ := 1
  have hi : 0 ≤ I := Matrix.PosSemidef.one.nonneg
  have hU' : S + η • I ≤ (1 + η) • I := by
    rw [add_smul, one_smul]
    exact add_le_add hS le_rfl
  have a : ‖S + η • I - Aᴴ * A‖ ≤ (1 + η) * δ := by
    apply op_le_of_psd_le_scalar (sub_nonneg.mpr hU) (by positivity)
    rw [mul_comm, ← smul_smul]
    exact hδU.trans (mono_smul_psd hU' hδ)
  have b : ‖η • I‖ ≤ η := op_le_of_psd_le_scalar
    (by simpa using mono_smul_psd hi hη) hη le_rfl
  have eq : S - Aᴴ * A = S + η • I - Aᴴ * A - η • I := by abel
  rw [eq, add_comm η ((1+η)*δ)]
  exact (norm_sub_le _ _).trans (add_le_add a b)

omit [DecidableEq J] in
lemma weighted_product (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x)
    (A B : Ω → Matrix J ι ℝ) {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t)
    (ha : ∑ x, p x * frobSq (A x) ≤ R)
    (hb : ∑ x, p x * frobSq (B x) ≤ R * t^2) :
    ∑ x, p x * (‖A x‖ * ‖B x‖) ≤ R * t := by
  have aux (M : Ω → Matrix J ι ℝ) :
      ∑ x, p x * ‖M x‖ ^ 2 ≤ ∑ x, p x * frobSq (M x) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (op_sq_le_frobSq _) (hp x)
  refine (sq_le_sq₀ (sum_nonneg fun x _ => mul_nonneg (hp x)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity)).mp ?_
  calc
    _ ≤ (∑ x, p x * ‖A x‖^2) * (∑ x, p x * ‖B x‖^2) :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ
        (fun x _ => mul_nonneg (hp x) (sq_nonneg _))
        (fun x _ => mul_nonneg (hp x) (sq_nonneg _)) (by intros; apply le_of_eq; ring)
    _ ≤ R * (R * t^2) := mul_le_mul ((aux A).trans ha) ((aux B).trans hb)
      (sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)) hR
    _ = _ := by ring

/-- Final projection of Section 5. The approximation tail is an L² bound
on the rectangular frame. The conclusion is in mean operator norm on its square.
For the paper's constants use t = exp(−vd/4). -/
theorem projection_bound (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (S : Ω → Matrix ι ι ℝ) (F L : Ω → Matrix J ι ℝ) {η δ t : ℝ}
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hS : ∀ x, S x ≤ 1)
    (hU : ∀ x, (F x)ᴴ * F x ≤ S x + η • (1 : Matrix ι ι ℝ))
    (hδU : ∀ x, S x + η • (1 : Matrix ι ι ℝ) - (F x)ᴴ * F x ≤
       δ • (S x + η • (1 : Matrix ι ι ℝ)))
    (hL : ∑ x, p x * frobSq (L x) ≤ ∑ x, p x * frobSq (F x))
    (htail : ∑ x, p x * frobSq (F x - L x) ≤
       (Fintype.card ι : ℝ) * (1+η) * t^2) :
    ∑ x, p x * ‖S x - (L x)ᴴ * L x‖ ≤
       η + (1+η) * δ + 2 * Fintype.card ι * (1+η) * t := by
  let R : ℝ := (Fintype.card ι : ℝ) * (1+η)
  have hR : 0 ≤ R := by unfold R; positivity
  have hF : ∑ x, p x * frobSq (F x) ≤ R := by
    calc
      _ ≤ ∑ x, p x * R := by
        apply sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hp x)
        apply mass_bound
        apply (hU x).trans
        rw [add_smul, one_smul]
        exact add_le_add (hS x) le_rfl
      _ = R := by rw [← Finset.sum_mul, hp1, one_mul]
  have h1 := weighted_product p hp F (fun x => F x - L x) hR ht hF htail
  have h2 := weighted_product p hp L (fun x => F x - L x) hR ht (hL.trans hF) htail
  calc
    _ ≤ ∑ x, p x * (η + (1+η) * δ +
        (‖F x‖ * ‖F x - L x‖ + ‖L x‖ * ‖F x - L x‖)) := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hp x)
      have he : S x - (L x)ᴴ * L x = (S x - (F x)ᴴ * F x) +
        ((F x)ᴴ * F x - (L x)ᴴ * L x) := by abel
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add
        (floor_error hη hδ (hS x) (hU x) (hδU x)) (gram_difference _ _))
    _ ≤ η + (1+η) * δ + (R*t + R*t) := by
      simp only [mul_add, sum_add_distrib]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hp1, one_mul, one_mul]
      exact add_le_add (le_refl _) (add_le_add h1 h2)
    _ = _ := by unfold R; ring

end SmoothLift.Projection

namespace SmoothLift.Projection
section Transport
variable {I α β J ι τ : Type*} [Fintype J] [Fintype ι] [Fintype τ]
  [Fintype I] [Fintype α] [Fintype β] [DecidableEq I] [DecidableEq ι]

/-- A mixture of coordinatewise substitutions indexed by the shared random seed t. -/
def image (φ : τ → I → β → α) (t : τ) (y : I → β) : I → α :=
  fun i => φ t i (y i)

def stack (q : τ → ℝ) (φ : τ → I → β → α) (L : (I → α) → Matrix J ι ℝ)
    (y : I → β) : Matrix (τ × J) ι ℝ :=
  Matrix.of fun p j => Real.sqrt (q p.1) * L (image φ p.1 y) p.2 j

omit [Fintype ι] [Fintype I] [Fintype α] [Fintype β] [DecidableEq I] [DecidableEq ι] in
lemma stacked_gram (q : τ → ℝ) (hq : ∀ t, 0 ≤ q t) (φ : τ → I → β → α)
    (L : (I → α) → Matrix J ι ℝ) (y : I → β) :
    (stack q φ L y)ᴴ * stack q φ L y =
      ∑ t, q t • ((L (image φ t y))ᴴ * L (image φ t y)) := by
  ext u v
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, conjTranspose_apply, star_trivial, stack,
    Matrix.of_apply, Finset.mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hq t)]

/-- Transport a degree-bounded Gram approximation to the final product state by
local random substitutions. The hypothesis on the law says precisely that a draw
from pβ followed by an independent random substitution has law pα. -/
theorem transport
    (q : τ → ℝ) (hq : ∀ t, 0 ≤ q t) (φ : τ → I → β → α)
    (pα : (I → α) → ℝ) (pβ : (I → β) → ℝ) (hpβ : ∀ y, 0 ≤ pβ y)
    (hlaw : ∀ f : (I → α) → ℝ,
      ∑ y, pβ y * (∑ t, q t * f (image φ t y)) = ∑ x, pα x * f x)
    (S : (I → α) → Matrix ι ι ℝ) (L : (I → α) → Matrix J ι ℝ)
    {d : ℕ} (hL : ∀ j u, DegreeLT d (fun x => L x j u)) :
    ∃ H : (I → β) → Matrix (τ × J) ι ℝ,
      (∀ j u, DegreeLT d (fun y => H y j u)) ∧
      ∑ y, pβ y * ‖(∑ t, q t • S (image φ t y)) - (H y)ᴴ * H y‖ ≤
      ∑ x, pα x * ‖S x - (L x)ᴴ * L x‖ := by
  refine ⟨stack q φ L, ?_, ?_⟩
  · intro j u
    exact .smul _ ((hL j.2 u).comp (φ j.1))
  · rw [← hlaw (fun x => ‖S x - (L x)ᴴ * L x‖)]
    apply sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ (hpβ y)
    rw [stacked_gram q hq φ, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro t _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hq t)]

end Transport
end SmoothLift.Projection

namespace SmoothLift.Projection
section ProductLaw
variable {I α β τ : Type*} [Fintype I] [DecidableEq I] [Fintype α]
    [Fintype β] [Fintype τ]

/-- Independent symbolwise draws induce the product of their pushforwards.
The vector weights need not be normalized. -/
lemma independent_draw (p : I → β → ℝ) (φ : I → β → α)
    (g : (I → α) → ℝ) [DecidableEq α] :
    ∑ y : I → β, (∏ i, p i (y i)) * g (fun i => φ i (y i)) =
    ∑ x : I → α, (∏ i, ∑ b, if φ i b = x i then p i b else 0) * g x := by
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset (I → α)))]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fintype.prod_ite_zero, ite_mul, zero_mul]
  conv_lhs => rw [← Fintype.sum_ite_eq (fun i => φ i (y i))
      (fun x => (∏ i, p i (y i)) * g x)]
  refine sum_congr rfl fun x _ => ?_
  simp [funext_iff]

/-- The law needed by transport is determined by one-coordinate marginal laws.
The random seed is a word with independent components. -/
theorem product_law (p : I → β → ℝ) (q : I → τ → ℝ)
    (φ : I → τ → β → α) [DecidableEq α] (g : (I → α) → ℝ) :
    ∑ y : I → β, (∏ i, p i (y i)) *
      (∑ t : I → τ, (∏ i, q i (t i)) * g (fun i => φ i (t i) (y i))) =
    ∑ x : I → α, (∏ i, ∑ b, p i b *
      (∑ u, if φ i u b = x i then q i u else 0)) * g x := by
  calc
    _ = ∑ y : I → β, (∏ i, p i (y i)) *
        (∑ x : I → α, (∏ i, ∑ u, if φ i u (y i) = x i then q i u else 0) * g x) := by
      refine sum_congr rfl fun y _ => congrArg _ ?_
      exact independent_draw q (fun i u => φ i u (y i)) g
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp only [← Finset.mul_sum, ← mul_assoc]
      rw [← Finset.sum_mul, Fintype.prod_sum]
      congr 1
      refine sum_congr rfl fun y _ => ?_
      rw [prod_mul_distrib]

end ProductLaw
end SmoothLift.Projection

namespace SmoothLift.Projection
section ProductKernel
variable {I α β J ι : Type*} [Fintype I] [DecidableEq I] [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Generate one random map by drawing independent values at each argument. -/
lemma sample_table (k : β → α → ℝ) (hk : ∀ b, ∑ a, k b a = 1)
    (b : β) (a : α) :
    (∑ t : β → α, if t b = a then ∏ j, k j (t j) else 0) = k b a := by
  let f : β → α → ℝ := fun j x => if b = j then (if x = a then k j x else 0) else k j x
  have h : ∀ t : β → α,
      (∏ j, f j (t j)) = if t b = a then ∏ j, k j (t j) else 0 := by
    intro t
    split
    · rename_i he
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : b = j
      · subst j; simp [f, he]
      · simp [f, hj]
    · rename_i he
      exact prod_eq_zero (mem_univ b) (by simp [f, he])
  simp_rw [← h]
  rw [← Fintype.prod_sum f]
  have hm : ∀ j, (∑ x, f j x) = if b = j then k j a else 1 := by
    intro j
    by_cases hj : b = j
    · simp [f, hj]
    · simp [f, hj, hk]
  simp_rw [hm]
  exact Fintype.prod_ite_eq b (fun j => k j a)

variable [Fintype J] [Fintype ι] [DecidableEq ι]

/-- Explicit transport for every finite product kernel, including the last
transition in the random-switch chain. All intermediate symbols are in α and
all final symbols in β. -/
theorem transport_kernel
    (k : I → β → α → ℝ) (hk : ∀ i b a, 0 ≤ k i b a) (hk1 : ∀ i b, ∑ a, k i b a = 1)
    (p : I → β → ℝ) (hp : ∀ i b, 0 ≤ p i b)
    (S : (I → α) → Matrix ι ι ℝ) (L : (I → α) → Matrix J ι ℝ)
    {d : ℕ} (hL : ∀ j u, DegreeLT d (fun x => L x j u)) :
    ∃ H : (I → β) → Matrix ((I → β → α) × J) ι ℝ,
      (∀ j u, DegreeLT d (fun y => H y j u)) ∧
      (∑ y : I → β, (∏ i, p i (y i)) *
        ‖(∑ x : I → α, (∏ i, k i (y i) (x i)) • S x) - (H y)ᴴ * H y‖) ≤
      ∑ x : I → α, (∏ i, ∑ b, p i b * k i b (x i)) * ‖S x - (L x)ᴴ * L x‖ := by
  let q := fun (i : I) (v : β → α) => ∏ b, k i b (v b)
  let φ := fun (t : I → β → α) (i : I) (b : β) => t i b
  have hm (i : I) (b : β) (a : α) :
      (∑ v : β → α, if v b = a then q i v else 0) = k i b a :=
    sample_table (k i) (hk1 i) b a
  have hq (t : I → β → α) : 0 ≤ ∏ i, q i (t i) :=
    prod_nonneg fun i _ => prod_nonneg fun b _ => hk i b _
  have hpp (y : I → β) : 0 ≤ ∏ i, p i (y i) := prod_nonneg fun i _ => hp i _
  have law (g : (I → α) → ℝ) :
      (∑ y : I → β, (∏ i, p i (y i)) * ∑ t : I → β → α,
        (∏ i, q i (t i)) * g (image φ t y)) =
      ∑ x : I → α, (∏ i, ∑ b, p i b * k i b (x i)) * g x := by
    simpa only [image, φ, hm] using! product_law p q (fun _ v b => v b) g
  have kernel (y : I → β) :
      (∑ t : I → β → α, (∏ i, q i (t i)) • S (image φ t y)) =
      ∑ x : I → α, (∏ i, k i (y i) (x i)) • S x := by
    ext u v
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, image, φ, hm] using!
      independent_draw q (fun i t => t (y i)) (fun x => S x u v)
  obtain ⟨H, hH, h⟩ := transport _ hq φ _ _ hpp law S L hL
  exact ⟨H, hH, by simpa only [kernel] using h⟩


variable [DecidableEq J]

/-- Law at the intermediate product state induced by independent backward transitions. -/
def earlier (k : I → β → α → ℝ) (p : I → β → ℝ) (x : I → α) : ℝ :=
  ∏ i, ∑ b, p i b * k i b (x i)

omit [DecidableEq α] [DecidableEq β] [Fintype α] [DecidableEq I] in
lemma earlier_nonneg
    (k : I → β → α → ℝ) (hk : ∀ i b a, 0 ≤ k i b a)
    (p : I → β → ℝ) (hp : ∀ i b, 0 ≤ p i b) (x : I → α) : 0 ≤ earlier k p x :=
  prod_nonneg fun i _ => sum_nonneg fun b _ => mul_nonneg (hp i b) (hk i b _)

omit [DecidableEq α] [DecidableEq β] in
lemma earlier_mass (k : I → β → α → ℝ) (hk1 : ∀ i b, ∑ a, k i b a = 1)
    (p : I → β → ℝ) (hp1 : ∀ i, ∑ b, p i b = 1) :
    ∑ x, earlier k p x = 1 := by
  unfold earlier
  rw [← Fintype.prod_sum (fun i a => ∑ b, p i b * k i b a)]
  apply prod_eq_one
  intro i _
  rw [sum_comm]
  simp only [← Finset.mul_sum, hk1, mul_one, hp1]

/-- Final projection and transport for an arbitrary finite product kernel. -/
theorem final_projection
    (k : I → β → α → ℝ) (hk : ∀ i b a, 0 ≤ k i b a) (hk1 : ∀ i b, ∑ a, k i b a = 1)
    (p : I → β → ℝ) (hp : ∀ i b, 0 ≤ p i b) (hp1 : ∀ i, ∑ b, p i b = 1)
    (S : (I → α) → Matrix ι ι ℝ) (F L : (I → α) → Matrix J ι ℝ)
    {d : ℕ} (hL : ∀ j u, DegreeLT d (fun x => L x j u))
    {η δ t : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hS : ∀ x, S x ≤ 1)
    (hU : ∀ x, (F x)ᴴ * F x ≤ S x + η • (1 : Matrix ι ι ℝ))
    (hδU : ∀ x, S x + η • (1 : Matrix ι ι ℝ) - (F x)ᴴ * F x ≤
       δ • (S x + η • (1 : Matrix ι ι ℝ)))
    (hproj : ∑ x, earlier k p x * frobSq (L x) ≤ ∑ x, earlier k p x * frobSq (F x))
    (htail : ∑ x, earlier k p x * frobSq (F x - L x) ≤
       (Fintype.card ι : ℝ) * (1+η) * t^2) :
    ∃ H : (I → β) → Matrix ((I → β → α) × J) ι ℝ,
      (∀ j u, DegreeLT d (fun y => H y j u)) ∧
      (∑ y : I → β, (∏ i, p i (y i)) *
        ‖(∑ x : I → α, (∏ i, k i (y i) (x i)) • S x) - (H y)ᴴ * H y‖) ≤
        η + (1+η) * δ + 2 * Fintype.card ι * (1+η) * t := by
  obtain ⟨H,hdeg,h⟩ := transport_kernel k hk hk1 p hp S L hL
  exact ⟨H,hdeg,h.trans (projection_bound (earlier k p) (earlier_nonneg k hk p hp)
    (earlier_mass k hk1 p hp1) S F L hη hδ ht hS hU hδU hproj htail)⟩

end ProductKernel
end SmoothLift.Projection
