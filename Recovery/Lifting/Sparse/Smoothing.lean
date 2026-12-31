import Lifting.Balanced.SOSEnd

/-!
# Fourth moment of the same frame used for Gram smoothing

Refinements of `transport_kernel`, `cut_error` and `smoothing`. We keep
the frame from the fourth-mean cut, and use Jensen on the trace
of its transported Gram matrix. This avoids a factor of the PSD rank.
-/

noncomputable section
namespace Balanced.Swap
open Finset Matrix SmoothLift.Projection
variable {I α β J ι τ : Type} [Fintype I] [DecidableEq I] [Fintype α]
    [Fintype β] [Fintype J] [Fintype ι] [DecidableEq α] [DecidableEq β]
theorem transport_kernel_fourth
    (k : I → β → α → ℝ) (hk : ∀ i b a, 0 ≤ k i b a) (hk1 : ∀ i b, ∑ a, k i b a = 1)
    (p : I → β → ℝ) (hp : ∀ i b, 0 ≤ p i b)
    (S : (I → α) → Matrix ι ι ℝ) (L : (I → α) → Matrix J ι ℝ)
    {d : ℕ} (hL : ∀ j u, DegreeLT d (fun x => L x j u)) :
    ∃ H : (I → β) → Matrix ((I → β → α) × J) ι ℝ,
      (∀ j u, DegreeLT d (fun y => H y j u)) ∧
      (∑ y : I → β, (∏ i, p i (y i)) *
        frobSq ((∑ x : I → α, (∏ i, k i (y i) (x i)) • S x) - (H y)ᴴ * H y)) ≤
      ∑ x : I → α, (∏ i, ∑ b, p i b * k i b (x i)) * frobSq (S x - (L x)ᴴ * L x) ∧
      (∑ y : I → β, (∏ i, p i (y i)) * frobSq (H y)^2) ≤
      ∑ x : I → α, (∏ i, ∑ b, p i b * k i b (x i)) * frobSq (L x)^2 := by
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
  have kernel (y : I → β) :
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
  refine ⟨stack P φ L, ?_, ?_, ?_⟩
  · intro j u
    exact .smul _ ((hL j.2 u).comp (φ j.1))
  case refine_3 =>
    rw [← law (fun x => frobSq (L x)^2)]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hpp y)
    rw [← trace_gram, stacked_gram P hq φ, Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, trace_gram]
    exact jensen_sq P hq h1 (fun t => frobSq (L (SmoothLift.Projection.image φ t y)))
  rw [← law (fun x => frobSq (S x - (L x)ᴴ * L x))]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hpp y)
  rw [← kernel y, stacked_gram P hq φ]
  unfold P
  rw [← sum_sub_distrib]
  simp only [← smul_sub]
  exact hj (fun t => S (SmoothLift.Projection.image φ t y) -
    (L (SmoothLift.Projection.image φ t y))ᴴ * L (SmoothLift.Projection.image φ t y))

end Balanced.Swap

namespace Balanced.Swap
open Finset Matrix
lemma frame_fourth {Ω J r : Type} [Fintype Ω] [Fintype J] [Fintype r] {E : ℝ}
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (F H : Ω → Matrix J r ℝ) (hF : ∀ x, frobSq (F x) ≤ 1)
    (he : (∑ x, p x * frobSq (F x - H x)^2) ≤ E) :
    (∑ x, p x * frobSq (H x)^2) ≤ 8 + 8 * E := by
  have hpoint (x) : frobSq (H x)^2 ≤ 8 + 8 * frobSq (F x - H x)^2 := by
    have hs := frob_sub (F x) (F x - H x)
    rw [sub_sub_cancel] at hs
    apply (pow_le_pow_left₀ (frobSq_nonneg _) (hs.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hF x) (by norm_num)) le_rfl)) 2).trans
    nlinarith [sq_nonneg (1 - frobSq (F x - H x))]
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hp x)).trans ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul,
    mul_left_comm (p _) (8:ℝ), ← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num))

set_option linter.concreteInstances false
variable [sys : SmoothLift.System]
open SmoothLift.Switch SmoothLift.FinalDegree SmoothLift.Reconstruct
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] {a b L η δ : ℝ}

theorem cut_error_fourth (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hL : 0 ≤ L)
    (hη : 0 < η) (hδ : 0 ≤ δ) (hlast : SmoothLift.End.LastCut n r a b L η δ)
    {C c : ℝ} (hfour : Fourth (rate a b) C c)
    (A : (Fin n → X) → Mat r) (hp : ∀ x, (A x).PosSemidef)
    (ht : ∀ x, (A x).trace ≤ 1) (d : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (H : W n → Matrix J r ℝ),
      (∀ i j, DegreeLT d (fun w => H w i j)) ∧
      (∑ w, μ b w * frobSq (Kmat 0 b (input A) w - (H w)ᴴ * H w))
        ≤ stageError η δ (C * Real.exp L * Real.exp (-c*d)) ∧
      (∑ w, μ b w * frobSq (H w)^2) ≤
        8 + stageError η δ (C * Real.exp L * Real.exp (-c*d)) := by
  obtain ⟨J,_,V,hV,_,he⟩ := hlast A hp (fun x => psd_le_one (hp x).nonneg (ht x))
  obtain ⟨T,htT,hF,hE⟩ := last_shrink ha hab hη hδ A hp ht V hV he
  obtain ⟨H,hH,h⟩ := fourth_cut ha hab hb hL hfour T htT hF d
  refine ⟨R n × J,inferInstance,H,hH,?_,?_⟩
  case refine_2 =>
    refine (frame_fourth (μ b) (SmoothLift.Tensor.mass_nonneg
      (fun _ => law_nn (ha.trans hab).le hb)) (muSum b) _ H hF h).trans ?_
    unfold stageError
    exact add_le_add le_rfl (le_add_of_nonneg_left (by positivity))
  exact avg_perturb (μ b) (SmoothLift.Tensor.mass_nonneg (fun _ => law_nn (ha.trans hab).le hb))
    (muSum b) _ _ H hF hE h

end Balanced.Swap

namespace SmoothLift
open Finset Matrix
open scoped MatrixOrder
set_option linter.concreteInstances false
variable [sys : System]
/-- Fiber smoothing estimate for all arities and matrix sizes. -/
def FourthEstimate (C c : ℝ) : Prop :=
  ∀ (n r d : ℕ) (A : (Fin n → sys.X) → Mat (Fin r)), (∀ x, (A x).PosSemidef) →
  (∀ x, (A x).trace ≤ 1) →
  ∃ (J : Type) (_ : Fintype J) (H : (Fin n → sys.Y) → Matrix J (Fin r) ℝ),
    (∀ i j, Balanced.Swap.DegreeLT d (fun w => H w i j)) ∧
    (∑ w : Fin n → sys.Y, (∏ i, sys.output (w i)) *
      Balanced.Swap.frobSq ((∑ x : Fin n → sys.X, (∏ i, sys.posterior (w i) (x i)) • A x)
        - (H w)ᴴ * H w)) ≤ (C * Real.exp (-c * d))^2 ∧
    (∑ w : Fin n → sys.Y, (∏ i, sys.output (w i)) *
      Balanced.Swap.frobSq (H w)^2) ≤ 8 + C^2


open Switch FinalDegree
namespace End
variable {n : ℕ} {r : Type}
lemma transport_fourth [Fintype r] {J : Type} [Fintype J] {b E D : ℝ} {d : ℕ}
    (hb : 0 < b) (hb' : b ≤ 1)
    (A : (Fin n → X) → Mat r) (L : W n → Matrix J r ℝ)
    (hL : ∀ i j, Balanced.Swap.DegreeLT d (fun w => L w i j))
    (he : (∑ w, Reconstruct.μ b w *
      Balanced.Swap.frobSq (Kmat 0 b (input A) w - (L w)ᴴ * L w)) ≤ E)
    (hf : (∑ w, Reconstruct.μ b w * Balanced.Swap.frobSq (L w)^2) ≤ D) :
    ∃ (J' : Type) (_ : Fintype J') (H : (Fin n → Y) → Matrix J' r ℝ),
      (∀ i j, Balanced.Swap.DegreeLT d (fun w => H w i j)) ∧
      (∑ w : Fin n → Y, (∏ i, sys.output (w i)) *
        Balanced.Swap.frobSq ((∑ x : Fin n → X, (∏ i, sys.posterior (w i) (x i)) • A x)
          - (H w)ᴴ * H w)) ≤ E ∧
      (∑ w : Fin n → Y, (∏ i, sys.output (w i)) * Balanced.Swap.frobSq (H w)^2) ≤ D := by
  have hk (y : Y) (z : I) : 0 ≤ kernel b y z := by
    cases z with
    | inl x => exact mul_nonneg (sub_nonneg.mpr hb') (sys.knn _ _)
    | inr y => simp only [kernel]; split <;> positivity
  have htarget (y : Fin n → Y) :
      (∑ z : W n, (∏ i, kernel b (y i) (z i)) • Kmat 0 b (input A) z) =
      ∑ x : Fin n → X, (∏ i, sys.posterior (y i) (x i)) • A x := by
    rw [← initial, ← tower_Kmat 0 b 1 hb]
    simp only [Kmat, div_one, embed, kernelAll]
  obtain ⟨H,hH,h,h4⟩ := Balanced.Swap.transport_kernel_fourth (I:=Fin n)
    (fun _ => kernel b) (fun _ => hk) (fun _ => kernel_one b)
    (fun _ => sys.output) (fun _ => sys.onn) (Kmat 0 b (input A)) L hL
  refine ⟨_,inferInstance,H,hH,?_,?_⟩
  simp_rw [htarget, earlier_law] at h
  · exact h.trans he
  · simp_rw [earlier_law] at h4
    exact h4.trans hf

end End


open Corrected

omit sys in
/-- Uniform in alphabets, arity and matrix dimension. Only the one-letter
centered contraction parameter determines the constants. -/
theorem smoothing_fourth_uniform {ρ : ℝ} (hρ : ρ < 1) :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ s : System, s.ρ = ρ → @FourthEstimate s K k := by
  have hν : 0 < Local.degreeTilt 0 (1/32) ρ := by
    have h : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    exact Real.log_pos (lt_add_of_pos_right _ (mul_pos (mul_pos h (sub_pos.mpr hρ))
      (by norm_num)))
  obtain ⟨C,c,hC,hc,hfour⟩ := Balanced.Swap.fourth _ hν
  obtain ⟨K,k,hK,hk,hscale⟩ := choose_scale hC hc
  refine ⟨K,k,hK,hk,?_⟩
  intro s hs n r d A hp ht
  let _ : System := s
  obtain ⟨m,hL,hE⟩ := hscale d
  have hν' : rate (time m m) (time m (m+1)) = Local.degreeTilt 0 (1/32) ρ := by
    simp only [rate, Local.degreeTilt, last_length, sub_zero]
    rw [← hs]
  have hh : Balanced.Swap.Fourth (rate (time m m) (time m (m+1))) C c := by
    rw [hν']
    exact hfour
  have hb : time m (m+1) ≤ 1 := by linarith [time_hi m]
  obtain ⟨J,_,L,hdeg,he,h4⟩ := Balanced.Swap.cut_error_fourth
    (time_pos m m) (time_strict m m) hb hL (η_pos m)
    (Scales.delta_bounds (m+1)).1.le (last_cut m n (Fin r)) hh A hp ht d
  refine End.transport_fourth (time_pos m (m+1)) hb A L hdeg (he.trans hE) ?_
  have hx : Real.exp (-k * d) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (by positivity))
  exact h4.trans (add_le_add le_rfl (hE.trans
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hK.le hx) 2)))


theorem smoothing_fourth : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ FourthEstimate C c := by
  obtain ⟨C,c,hC,hc,h⟩ := smoothing_fourth_uniform sys.lt
  exact ⟨C,c,hC,hc,h sys rfl⟩

end SmoothLift
