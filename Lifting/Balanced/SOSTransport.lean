module

public import Lifting.Balanced.Smooth.Projection
public import Lifting.Balanced.SOSGram

@[expose] public section

/-! Transport of frames and Gram matrices by a product kernel. -/

noncomputable section
namespace Balanced.Swap
open Finset Matrix SmoothLift.Projection
variable {I α β J ι : Type} [Fintype I] [DecidableEq I] [Fintype α]
    [Fintype β] [Fintype J] [Fintype ι] [DecidableEq α] [DecidableEq β]

/-- Stack every frame using the same random table. The map preserves the degree
bound and transports Gram matrices exactly. Its fourth-moment bound also
applies to differences of frames, by linearity. -/
theorem exists_kernel_stack
    (k : I → β → α → ℝ) (hk : ∀ i b a, 0 ≤ k i b a) (hk1 : ∀ i b, ∑ a, k i b a = 1)
    (p : I → β → ℝ) (hp : ∀ i b, 0 ≤ p i b) :
    ∃ T : ((I → α) → Matrix J ι ℝ) →ₗ[ℝ] ((I → β) → Matrix ((I → β → α) × J) ι ℝ),
      (∀ F y, (T F y)ᴴ * T F y = ∑ x : I → α, (∏ i, k i (y i) (x i)) • ((F x)ᴴ * F x)) ∧
      (∀ L {d : ℕ}, (∀ j u, DegreeLT d (fun x => L x j u)) →
        ∀ j u, DegreeLT d (fun y => T L y j u)) ∧
      (∀ L, (∑ y : I → β, (∏ i, p i (y i)) * frobSq (T L y)^2) ≤
        ∑ x : I → α, (∏ i, ∑ b, p i b * k i b (x i)) * frobSq (L x)^2) ∧
      ∀ (S : (I → α) → Matrix ι ι ℝ) L,
        (∑ y : I → β, (∏ i, p i (y i)) *
          frobSq ((∑ x : I → α, (∏ i, k i (y i) (x i)) • S x) - (T L y)ᴴ * T L y)) ≤
        ∑ x : I → α, (∏ i, ∑ b, p i b * k i b (x i)) * frobSq (S x - (L x)ᴴ * L x) := by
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
        (∏ i, q i (t i)) * g (SmoothLift.Projection.image φ t y)) =
      ∑ x : I → α, (∏ i, ∑ b, p i b * k i b (x i)) * g x := by
    simpa only [SmoothLift.Projection.image, φ, hm] using! product_law p q (fun _ v b => v b) g
  have kernel (S : (I → α) → Matrix ι ι ℝ) (y : I → β) :
      (∑ t : I → β → α, (∏ i, q i (t i)) • S (SmoothLift.Projection.image φ t y)) =
      ∑ x : I → α, (∏ i, k i (y i) (x i)) • S x := by
    ext u v
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, SmoothLift.Projection.image, φ, hm] using!
      independent_draw q (fun i t => t (y i)) (fun x => S x u v)

  let P := fun t : I → β → α => ∏ i, q i (t i)
  have h1 : ∑ t, P t = 1 := by
    unfold P
    rw [← Fintype.prod_sum q]
    refine prod_eq_one fun i _ => ?_
    unfold q
    rw [← Fintype.prod_sum (k i)]
    exact prod_eq_one fun b _ => hk1 i b
  have hj (f : (I → β → α) → Matrix ι ι ℝ) :
      frobSq (∑ t, P t • f t) ≤ ∑ t, P t * frobSq (f t) := by
    simp only [frobSq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm (f:= fun t i => ∑ j, P t * (f t i j)^2)]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm (f:= fun t j => P t * (f t i j)^2)]
    exact sum_le_sum fun j _ => jensen_sq P hq h1 (fun t => f t i j)
  refine ⟨{ toFun := stack P φ
            map_add' := by intro F L; ext; simp [stack, mul_add]
            map_smul' := by intro a F; ext; simp [stack, mul_left_comm] }, ?_⟩
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F y
    rw [stacked_gram P hq φ]
    exact kernel (fun x => (F x)ᴴ * F x) y
  · intro L d hL j u
    exact .smul _ ((hL j.2 u).comp (φ j.1))
  · intro L
    rw [← law (fun x => frobSq (L x)^2)]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hpp y)
    rw [← trace_gram, stacked_gram P hq φ, Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, trace_gram]
    exact jensen_sq P hq h1 (fun t => frobSq (L (SmoothLift.Projection.image φ t y)))
  intro S L
  rw [← law (fun x => frobSq (S x - (L x)ᴴ * L x))]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hpp y)
  rw [← kernel S y, stacked_gram P hq φ]
  unfold P
  rw [← sum_sub_distrib]
  simp only [← smul_sub]
  exact hj (fun t => S (SmoothLift.Projection.image φ t y) -
    (L (SmoothLift.Projection.image φ t y))ᴴ * L (SmoothLift.Projection.image φ t y))

theorem transport_kernel
    (k : I → β → α → ℝ) (hk : ∀ i b a, 0 ≤ k i b a) (hk1 : ∀ i b, ∑ a, k i b a = 1)
    (p : I → β → ℝ) (hp : ∀ i b, 0 ≤ p i b)
    (S : (I → α) → Matrix ι ι ℝ) (L : (I → α) → Matrix J ι ℝ)
    {d : ℕ} (hL : ∀ j u, DegreeLT d (fun x => L x j u)) :
    ∃ H : (I → β) → Matrix ((I → β → α) × J) ι ℝ,
      (∀ j u, DegreeLT d (fun y => H y j u)) ∧
      (∑ y : I → β, (∏ i, p i (y i)) *
        frobSq ((∑ x : I → α, (∏ i, k i (y i) (x i)) • S x) - (H y)ᴴ * H y)) ≤
      ∑ x : I → α, (∏ i, ∑ b, p i b * k i b (x i)) * frobSq (S x - (L x)ᴴ * L x) := by
  obtain ⟨T, _, hdeg, _, herr⟩ := exists_kernel_stack (J := J) (ι := ι) k hk hk1 p hp
  exact ⟨T L, hdeg L hL, herr S L⟩

end Balanced.Swap
