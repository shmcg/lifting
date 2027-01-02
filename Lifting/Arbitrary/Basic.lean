import Lifting.Balanced.Gap

/-! Uniform conditional means for arbitrary finite surjective Boolean gadgets.
The two signs need not have the same number of encodings. -/
noncomputable section
open Finset Balanced
open scoped BigOperators
namespace Arbitrary
variable {X Y : Type} [Fintype X] [Fintype Y]

structure Gadget (X Y : Type) where
  g : X → Y → Bool
  onto : ∀ b, ∃ x y, g x y = b

namespace Gadget
def flip (G : Gadget X Y) : Gadget Y X :=
  ⟨fun y x => G.g x y, fun b => by obtain ⟨x,y,h⟩ := G.onto b; exact ⟨y,x,h⟩⟩
def edge (G : Gadget X Y) (b : Bool) (x : X) (y : Y) : ℝ := if G.g x y = b then 1 else 0
def freq (G : Gadget X Y) (b : Bool) : ℝ := 𝔼 x, 𝔼 y, G.edge b x y
def dens (G : Gadget X Y) (b : Bool) (x : X) (y : Y) : ℝ := G.edge b x y / G.freq b
def kernel (G : Gadget X Y) (x : X) (w : Y × Y) : ℝ :=
  G.dens false x w.1 * G.dens true x w.2
def mass (G : Gadget X Y) (w : Y × Y) : ℝ := 𝔼 x, G.kernel x w
end Gadget

class Regular (G : Gadget X Y) : Prop where
  row : ∀ b x, (𝔼 y, G.dens b x y) = 1
  col : ∀ b y, (𝔼 x, G.dens b x y) = 1

/-- The only real labels agreeing along every edge are constants.
This is connectivity of the bipartite graph of color b. -/
def Connected (G : Gadget X Y) (b : Bool) : Prop :=
  ∀ (u : X → ℝ) (v : Y → ℝ), (∀ x y, G.g x y = b → u x = v y) →
    ∀ x y, u x = v y

def Good (G : Gadget X Y) : Prop := Regular G ∧ ∀ b, Connected G b

def profile (G : Gadget X Y) {n : ℕ}
    (M : (Fin n → X) → (Fin n → Y) → ℝ) (z : Word n) : ℝ :=
  𝔼 x, 𝔼 y, M x y * ∏ i, G.dens (z i) (x i) (y i)

namespace Gadget
variable (G : Gadget X Y)

lemma freq_pos (b : Bool) : 0 < G.freq b := by
  have nn (x : X) (y : Y) : 0 ≤ G.edge b x y := by unfold edge; split <;> norm_num
  have nx (x : X) : 0 ≤ 𝔼 y, G.edge b x y := expect_nonneg fun _ _ => nn x _
  refine lt_of_le_of_ne (expect_nonneg fun x _ => nx x) ?_
  intro he
  obtain ⟨x,y,h⟩ := G.onto b
  have hz := (expect_eq_zero_iff_of_nonneg (fun x _ => nx x)).mp he.symm x (mem_univ x)
  have hf := (expect_eq_zero_iff_of_nonneg (fun y _ => nn x y)).mp hz y (mem_univ y)
  simp [edge,h] at hf

lemma dens_nonneg (b : Bool) (x : X) (y : Y) : 0 ≤ G.dens b x y :=
  div_nonneg (by unfold edge; split <;> norm_num) (G.freq_pos b).le

lemma dens_mean (b : Bool) : (𝔼 x, 𝔼 y, G.dens b x y) = 1 := by
  simp only [dens, ← expect_div]
  exact div_self (G.freq_pos b).ne'

lemma flip_freq (b : Bool) : G.flip.freq b = G.freq b := by
  unfold freq
  rw [expect_comm]
  rfl

lemma flip_dens (b : Bool) (x : X) (y : Y) : G.flip.dens b y x = G.dens b x y := by
  rw [dens, dens, flip_freq]; rfl

lemma row [Regular G] (b : Bool) (x : X) : (𝔼 y, G.dens b x y) = 1 :=
  Regular.row b x
lemma col [Regular G] (b : Bool) (y : Y) : (𝔼 x, G.dens b x y) = 1 :=
  Regular.col b y

instance flipRegular [Regular G] : Regular G.flip where
  row b y := by simp only [flip_dens, G.col]
  col b x := by simp only [flip_dens, G.row]

omit [Fintype X] [Fintype Y] in
lemma flip_connected (b : Bool) (h : Connected G b) : Connected G.flip b := by
  intro u v he y x
  exact (h v u (fun i j hij => (he j i hij).symm) x y).symm
end Gadget
end Arbitrary
