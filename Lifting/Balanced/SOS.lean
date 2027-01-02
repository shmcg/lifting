module

public import Lifting.Balanced.SOSFiber
public import Lifting.Balanced.SOSNormalize
public import Lifting.Balanced.Gap
public import Lifting.Balanced.Smooth.Degree

@[expose] public section

/-!
# SOS transfer for a balanced gadget

The cone and Gram decomposition work for any coordinate type. Swap
transfer uses them on `Fin n` after smoothing the row factor.
-/

noncomputable section
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset
namespace Balanced.Swap

variable {J : Type}
abbrev Mat (R : Type) := Matrix R R ℝ

lemma sum_closed {Z : Type} (P : (Z → ℝ) → Prop) (h₀ : P (fun _ => 0))
    (ha : ∀ f g, P f → P g → P (fun x => f x + g x))
    (s : Finset J) (f : J → Z → ℝ) (hf : ∀ j, P (f j)) :
    P (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h₀
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ha _ _ (hf j) ih

end Balanced.Swap

namespace SOSLift
open Balanced.Swap (DegreeLT sum_closed)
variable {ι R J : Type} {d : ℕ}
abbrev Word (ι : Type) := ι → Bool
abbrev Mat (R : Type) := Matrix R R ℝ

/-- Root degree strictly below d. -/
inductive SOS (d : ℕ) : (Word ι → ℝ) → Prop
  | zero : SOS d (fun _ => 0)
  | square {f : Word ι → ℝ} (h : DegreeLT d f) : SOS d (fun x => f x ^ 2)
  | add {f g : Word ι → ℝ} (hf : SOS d f) (hg : SOS d g) :
      SOS d (fun x => f x + g x)
  | scale {f : Word ι → ℝ} {a : ℝ} (h : 0 ≤ a) (hf : SOS d f) :
      SOS d (fun x => a * f x)

lemma SOS.sum {f : J → Word ι → ℝ} (s : Finset J) (h : ∀ j, SOS d (f j)) :
    SOS d (fun z => ∑ j ∈ s, f j z) :=
  sum_closed _ .zero (fun _ _ => SOS.add) s f h

lemma SOS.avg [Fintype J] {f : J → Word ι → ℝ} (h : ∀ j, SOS d (f j)) :
    SOS d (fun z => 𝔼 j, f j z) := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  exact .scale (by positivity) (.sum univ h)

variable [Fintype R] [Fintype J]

theorem gram_sos (H : Word ι → Matrix J R ℝ)
    (hH : ∀ j k, DegreeLT d (fun z => H z j k)) (B : Mat R) (hB : B.PosSemidef) :
    SOS d (fun z => ((H z)ᴴ * H z * B).trace) := by
  classical
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hB)
  simp only [star_eq_conjTranspose]
  let V := fun z => H z * Dᴴ
  have hg (z) : ((H z)ᴴ * H z * (Dᴴ * D)).trace =
      ∑ i, ∑ j, (V z j i)^2 := by
    rw [Matrix.trace_mul_cycle']
    have eq : D * ((H z)ᴴ * H z * Dᴴ) = (V z)ᴴ * V z := by
      simp [V, Matrix.mul_assoc]
    rw [eq]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  simp_rw [hg]
  apply SOS.sum
  intro i
  apply SOS.sum
  intro j
  apply SOS.square
  simp only [V, Matrix.mul_apply]
  exact sum_closed _ .zero (fun _ _ => DegreeLT.add) univ
    (fun k z => H z j k * Dᴴ k i) (fun k => by
      simp_rw [mul_comm _ (Dᴴ k i)]
      exact .smul _ (hH j k))

end SOSLift

namespace Balanced.Swap
variable {n d : ℕ} {R J : Type}

/-- The swap transfer uses the cone on words of length `n`. -/
abbrev SOS (d : ℕ) (f : Word n → ℝ) := SOSLift.SOS d f
namespace SOS
export SOSLift.SOS (rec recOn casesOn)

theorem zero : SOS (n := n) d (fun _ => 0) := SOSLift.SOS.zero
theorem square {f : Word n → ℝ} (h : DegreeLT d f) : SOS d (fun x => f x ^ 2) :=
  SOSLift.SOS.square h
theorem add {f g : Word n → ℝ} (hf : SOS d f) (hg : SOS d g) : SOS d (fun x => f x + g x) :=
  SOSLift.SOS.add hf hg
theorem scale {f : Word n → ℝ} {a : ℝ} (h : 0 ≤ a) (hf : SOS d f) :
    SOS d (fun x => a * f x) := SOSLift.SOS.scale h hf
theorem sum {f : J → Word n → ℝ} (s : Finset J) (h : ∀ j, SOS d (f j)) :
    SOS d (fun z => ∑ j ∈ s, f j z) := SOSLift.SOS.sum s h
theorem avg [Fintype J] {f : J → Word n → ℝ} (h : ∀ j, SOS d (f j)) :
    SOS d (fun z => 𝔼 j, f j z) := SOSLift.SOS.avg h

end SOS

variable [Fintype R] [Fintype J]

theorem gram_sos (H : Word n → Matrix J R ℝ)
    (hH : ∀ j k, DegreeLT d (fun z => H z j k)) (B : Mat R) (hB : B.PosSemidef) :
    SOS d (fun z => ((H z)ᴴ * H z * B).trace) :=
  SOSLift.gram_sos H hH B hB

def flat (A : Mat R) (p : R × R) := A p.1 p.2
def rev (B : Mat R) (p : R × R) := B p.2 p.1

lemma flat_rev (A B : Mat R) : (∑ p, flat A p * rev B p) = (A * B).trace := by
  simp [flat, rev, Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply]

lemma rev_energy (B : Mat R) (hB : B.PosSemidef) :
    (∑ p, rev B p ^ 2) ≤ B.trace ^ 2 := by
  classical
  obtain ⟨D,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  simp only [rev, star_eq_conjTranspose, Fintype.sum_prod_type, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial]
  rw [sq (∑ i, ∑ k, D k i * D k i), Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa [sq, mul_comm] using
    sum_mul_sq_le_sq_mul_sq univ (fun k => D k j) (fun k => D k i)

variable {T X Y : Type} [PairChannel T X Y] [Fintype X] [Fintype Y]
/-- Mean-square Frobenius approximation of a conditioned PSD factor by
a low-degree matrix square, at one cutoff and one dimension. -/
def GramSmooth (G : T) (n r d : ℕ) (ε : ℝ) : Prop :=
  ∀ A : (Fin n → X) → Mat (Fin r), (∀ x, (A x).PosSemidef) → (∀ x, (A x).trace ≤ 1) →
    ∃ (k : ℕ) (H : Pairs n Y → Matrix (Fin k) (Fin r) ℝ),
      (∀ i j, DegreeLT d (fun w => H w i j)) ∧
      energy (density G) (fun w p => smooth G (fun x => flat (A x)) w p -
        flat ((H w)ᴴ * H w) p) ≤ ε ^ 2

theorem corr_gram_sos (G : T) (H : Pairs n Y → Matrix J R ℝ)
    (hH : ∀ i j, DegreeLT d (fun w => H w i j)) (B : (Fin n → Y) → Mat R)
    (hB : ∀ y, (B y).PosSemidef) :
    SOS d (corr (density G) (fun w => flat ((H w)ᴴ * H w)) (fun w => rev (B (first w)))) := by
  unfold corr
  simp only [flat_rev]
  apply SOS.avg
  intro w
  refine .scale (density_nonneg G w) ?_
  refine gram_sos (fun z => H (act z w)) ?_ _ (hB (first w))
  intro i j
  exact (hH i j).comp (fun k (b : Bool) => if b then (w k).swap else w k)


variable [Nonempty X] [Nonempty Y] {r : ℕ} {ε L : ℝ}

/-- Swap transfer, including normalization and the exact rank factor. -/
theorem recover_of_channel (G : T) [UniformPair G]
    (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    (hA : ∀ x, (A x).PosSemidef) (hB : ∀ y, (B y).PosSemidef)
    (hM : ∀ x y, (A x * B y).trace ≤ L) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hs : GramSmooth G n r d ε) :
    ∃ q, SOS d q ∧
      (∑ s, |fourier (fun z => pairProfile G (fun x y => (A x * B y).trace) z - q z) s|) ≤
      ε * (r * L) := by
  obtain ⟨A',B',hA',hB',ha,hb,he⟩ := normalize_PSD A B hA hB hM
  obtain ⟨k,H,hH,he'⟩ := hs A' hA' ha
  refine ⟨_,corr_gram_sos G H hH B' hB',?_⟩
  have ht := pairProfile_transfer G (fun x => flat (A' x)) (fun y => rev (B' y))
    (fun w => flat ((H w)ᴴ * H w))
  simp only [flat_rev, he] at ht
  have hbe : (𝔼 y, ∑ p, rev (B' y) p ^ 2) ≤ (r * L)^2 := by
    refine expect_le univ_nonempty fun y _ => ?_
    refine (rev_energy _ (hB' y)).trans ?_
    exact pow_le_pow_left₀ (hB' y).trace_nonneg (by simpa using hb y) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact ht.trans (mul_le_mul he' hbe
    (expect_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem recover (G : Gadget X Y)
    (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    (hA : ∀ x, (A x).PosSemidef) (hB : ∀ y, (B y).PosSemidef)
    (hM : ∀ x y, (A x * B y).trace ≤ L) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hs : GramSmooth G n r d ε) :
    ∃ q, SOS d q ∧
      (∑ s, |fourier (fun z => profile G (fun x y => (A x * B y).trace) z - q z) s|) ≤
      ε * (r * L) :=
  recover_of_channel G A B hA hB hM hL hε hs

end Balanced.Swap
