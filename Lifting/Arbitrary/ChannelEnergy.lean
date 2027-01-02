import Lifting.Balanced.Gap

/-!
A finite-dimensional version of the strict Jensen argument. We record
whether a difference is controlled by total conditional variance. The
resulting relation is transitive and can be used as a connectivity test.
No choice of eigenbasis or bound on the lengths of graph paths is needed.
-/
noncomputable section
open Finset
open scoped BigOperators
namespace Arbitrary.Dirichlet

variable {X W : Type} [Fintype X] [Fintype W]

def controlled (D : (X → ℝ) → ℝ) (x y : X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f, (f x - f y)^2 ≤ C * D f

omit [Fintype X] in
lemma refl {D : (X → ℝ) → ℝ} (h : ∀ f, 0 ≤ D f) (x : X) : controlled D x x := by
  exact ⟨1, one_pos, fun f => by simpa using h f⟩

omit [Fintype X] in
lemma symm {D : (X → ℝ) → ℝ} {x y : X} (h : controlled D x y) :
    controlled D y x := by
  obtain ⟨C,hC,hf⟩ := h
  exact ⟨C,hC,fun f => by rw [sub_sq_comm]; exact hf f⟩

omit [Fintype X] in
lemma trans {D : (X → ℝ) → ℝ} {x y z : X} (h : controlled D x y)
    (k : controlled D y z) : controlled D x z := by
  obtain ⟨C,hC,hf⟩ := h
  obtain ⟨E,hE,hg⟩ := k
  refine ⟨2*(C+E), by positivity, fun f => ?_⟩
  linarith only [hf f,hg f,sq_nonneg (f x - 2*f y + f z)]

lemma point_bound [Nonempty X] {f : X → ℝ} (hn : ∀ x, 0 ≤ f x) (x : X) :
    f x ≤ (Fintype.card X : ℝ) * (𝔼 y, f y) := by
  rw [Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ (by positivity)]
  exact single_le_sum (fun y _ => hn y) (mem_univ x)

variable [Nonempty X] [Nonempty W]

lemma witnesses {D : (X → ℝ) → ℝ} {K : X → W → ℝ} {T : (X → ℝ) → W → ℝ}
    (hK : ∀ i j, 0 ≤ K i j)
    (hid : ∀ f, D f = 𝔼 j, 𝔼 i, K i j * (f i - T f j)^2)
    {x z : X} {w : W} (hx : 0 < K x w) (hz : 0 < K z w) :
    controlled D x z := by
  let C := (Fintype.card X : ℝ) * Fintype.card W
  have hc : 0 < C := by unfold C; positivity
  have pt (f : X → ℝ) (i : X) (hi : 0 < K i w) :
      (f i - T f w)^2 ≤ C / K i w * D f := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hi, mul_comm _ (K i w), hid]
    let g := fun (j : W) (l : X) => K l j * (f l - T f j)^2
    have hg (j : W) (l : X) : 0 ≤ g j l := mul_nonneg (hK l j) (sq_nonneg _)
    unfold C
    rw [mul_assoc]
    exact (point_bound (hg w) i).trans (mul_le_mul_of_nonneg_left
      (point_bound (f := fun j => 𝔼 l, g j l)
        (fun j => expect_nonneg (fun l _ => hg j l)) w) (by positivity))
  refine ⟨2*(C/K x w + C/K z w), by positivity, fun f => ?_⟩
  linarith only [pt f x hx,pt f z hz,sq_nonneg (f x - 2*T f w + f z)]

omit [Nonempty W] in
theorem gap {D : (X → ℝ) → ℝ} (hD : ∀ f, 0 ≤ D f)
    (h : ∀ x z, controlled D x z) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ ∀ f, Balanced.variance f - D f ≤ k * Balanced.variance f := by
  unfold controlled at h
  choose C hC hle using h
  let B := (𝔼 x, 𝔼 z, C x z) + 2
  have hav : 0 ≤ (𝔼 x, 𝔼 z, C x z) := expect_nonneg fun x _ =>
    expect_nonneg fun z _ => (hC x z).le
  have hb : 1 < B := by unfold B; linarith
  have hb' : 0 < B := zero_lt_one.trans hb
  refine ⟨1-1/B, sub_pos.mpr (div_lt_self one_pos hb),
      sub_lt_self _ (one_div_pos.mpr hb'), fun f => ?_⟩
  have hf : Balanced.variance f ≤ B * D f := by
    rw [← Balanced.mean_halfsq]
    calc
      _ ≤ 𝔼 x, 𝔼 z, C x z * D f := by
        apply expect_le_expect; intro x _
        apply expect_le_expect; intro z _
        unfold Balanced.halfSq
        linarith only [sq_nonneg (f x - f z), hle x z f]
      _ ≤ _ := by
        simp only [← expect_mul]
        exact mul_le_mul_of_nonneg_right (by unfold B; linarith) (hD f)
  have he : 1 / B * Balanced.variance f ≤ D f := by
    rw [one_div, inv_mul_le_iff₀ hb']
    exact hf
  linarith

end Arbitrary.Dirichlet
