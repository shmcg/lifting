import Lifting.Arbitrary.Orientation

/-! Every biregular gadget with connected fibers supplies the common orientation
distribution used by the positive splitting argument. -/
noncomputable section
namespace Arbitrary.Gadget
open Finset Arbitrary.Positive
open Balanced (sgn variance variance_nonneg)
open scoped BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y)

abbrev Index (X Y : Type) := (Y × Y) ⊕ (X × X)

def weight : Index X Y → ℝ := Sum.elim
  (fun w => G.mass w / (Fintype.card (Y × Y) : ℝ) / 2)
  (fun w => G.flip.mass w / (Fintype.card (X × X) : ℝ) / 2)

lemma weight_nonneg (i : Index X Y) : 0 ≤ G.weight i := by
  rcases i with w|w
  · exact div_nonneg (div_nonneg (G.mass_nonneg w) (by positivity)) (by norm_num)
  · exact div_nonneg (div_nonneg (G.flip.mass_nonneg w) (by positivity)) (by norm_num)

lemma mix (f : Index X Y → ℝ) :
    (∑ i, G.weight i * f i) =
    ((𝔼 w, G.mass w * f (.inl w)) + (𝔼 w, G.flip.mass w * f (.inr w)))/2 := by
  rw [Fintype.sum_sum_type, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, add_div]
  simp only [weight, Sum.elim_inl, Sum.elim_inr, div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← sum_mul]

def firstM : Index X Y → (X → ℝ) → ℝ :=
  Sum.elim (fun i u => av (G.cond u) i) (fun i u => av (raw u) i)
def firstD : Index X Y → (X → ℝ) → ℝ :=
  Sum.elim (fun i u => dif (G.cond u) i) (fun i u => dif (raw u) i)

lemma dominates (i : Index X Y) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) :
    |G.firstD i u| ≤ G.firstM i u := by
  rcases i with i|i
  · exact av_dom (G.cond_nonneg hu) i
  · exact av_dom (f := raw u) (fun w => hu w.1) i

variable [Nonempty X] [Nonempty Y] [Regular G]

lemma firstEnergy {k : ℝ} (hc : ∀ u : X → ℝ, (𝔼 w, G.mass w * (G.cond u w)^2) ≤
    (𝔼 x, u x)^2 + k * variance u) (u : X → ℝ) {a : ℝ} (ha : 1 ≤ a) :
    (∑ i, G.weight i * ((G.firstM i u)^2 + a * (G.firstD i u)^2)) ≤
      (𝔼 x, u x)^2 + a * ((1+k)/2) * variance u := by
  rw [G.mix]
  exact G.orient_energy u ha (hc u)

def toPairing {k : ℝ}
    (hc : ∀ u : X → ℝ, (𝔼 w, G.mass w * (G.cond u w)^2) ≤
       (𝔼 x, u x)^2 + k * variance u)
    (hd : ∀ u : Y → ℝ, (𝔼 w, G.flip.mass w * (G.flip.cond u w)^2) ≤
       (𝔼 x, u x)^2 + k * variance u) :
    Pairing G (Index X Y) ((1+k)/2) where
  w := G.weight
  nn := G.weight_nonneg
  A := ⟨G.firstM, G.firstD, G.dominates, fun u _ ha => G.firstEnergy hc u ha⟩
  B := {
    m := fun i => G.flip.firstM i.swap
    d := fun i => G.flip.firstD i.swap
    dom := fun i => G.flip.dominates i.swap
    energy := by
      intro v a ha
      refine le_trans (le_of_eq ?_) (G.flip.firstEnergy hd v ha)
      apply Fintype.sum_equiv (Equiv.sumComm _ _)
      intro i
      cases i <;> rfl
  }
  eq := by
    intro u v b
    rw [G.mix]
    have right := G.flip.orient_eq v u b
    rw [expect_comm (f := fun y x => v y * u x * G.flip.dens b y x)] at right
    change _ = ((𝔼 w, G.mass w * (av (G.cond u) w * av (raw v) w +
       sgn b * dif (G.cond u) w * dif (raw v) w)) +
      (𝔼 w, G.flip.mass w * (av (raw u) w * av (G.flip.cond v) w +
       sgn b * dif (raw u) w * dif (G.flip.cond v) w))) / 2
    rw [G.orient_eq]
    have h : (𝔼 w, G.flip.mass w * (av (raw u) w * av (G.flip.cond v) w +
       sgn b * dif (raw u) w * dif (G.flip.cond v) w)) =
        (𝔼 x, 𝔼 y, u x * v y * G.dens b x y) := by
      convert right using 1
      · apply expect_congr rfl; intro i _; ring
      · apply expect_congr rfl; intro x _
        apply expect_congr rfl; intro y _
        rw [mul_comm (u x) (v y), G.flip_dens]
    rw [h]
    ring

theorem hasPairing (hc : ∀ b, Connected G b) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ Nonempty (Pairing G (Index X Y) κ) := by
  obtain ⟨l,hl,hl',hs⟩ := G.paired_contraction hc
  obtain ⟨r,hr,hr',ht⟩ := G.flip.paired_contraction (fun b => G.flip_connected b (hc b))
  let k := max l r
  have hk : k < 1 := max_lt hl' hr'
  have hk0 : 0 ≤ k := le_trans hl.le (le_max_left _ _)
  refine ⟨(1+k)/2, by linarith, by linarith, ⟨G.toPairing (k := k) ?_ ?_⟩⟩
  · intro u
    exact (hs u).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_left l r) (variance_nonneg u)) _)
  · intro v
    exact (ht v).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_right l r) (variance_nonneg v)) _)
end Arbitrary.Gadget
