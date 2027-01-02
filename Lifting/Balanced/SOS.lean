module

public import Lifting.Balanced.SOSFiber
public import Lifting.Balanced.SOSNormalize
public import Lifting.Balanced.Gap

@[expose] public section

/-!
# SOS transfer for a balanced gadget

We use the degree and cone definitions of Lifting.FourBit.SoS, adapted
to words of length n. The channel smoothing estimate is an explicit
input to the transfer, stated before pairing with the column factor.
-/

noncomputable section
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset
namespace Balanced.Swap

/-- Span of functions depending on fewer than d coordinates. -/
inductive DegreeLT {i α : Type*} (d : ℕ) : ((i → α) → ℝ) → Prop where
  | zero : DegreeLT d (fun _ => 0)
  | depends (s : Finset i) (hs : s.card < d) (f : (i → α) → ℝ)
      (hf : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y) : DegreeLT d f
  | add {f g : (i → α) → ℝ} (hf : DegreeLT d f) (hg : DegreeLT d g) :
      DegreeLT d (fun x => f x + g x)
  | smul (a : ℝ) {f : (i → α) → ℝ} (hf : DegreeLT d f) :
      DegreeLT d (fun x => a * f x)

theorem DegreeLT.comp {i α β : Type*} {d : ℕ} {f : (i → α) → ℝ}
    (hf : DegreeLT d f) (φ : i → β → α) :
    DegreeLT d (fun x : i → β => f (fun j => φ j (x j))) := by
  induction hf with
  | zero => exact .zero
  | depends s hs f hf =>
    refine .depends s hs _ ?_
    intro x y h
    apply hf
    intro j hj
    exact congrArg (φ j) (h j hj)
  | add _ _ hf hg => exact .add hf hg
  | smul a _ hf => exact .smul a hf

variable {n d : ℕ} {R J : Type}
abbrev Mat (R : Type) := Matrix R R ℝ

/-- Root degree strictly below d. -/
inductive SOS (d : ℕ) : (Word n → ℝ) → Prop
  | zero : SOS d (fun _ => 0)
  | square {f : Word n → ℝ} (h : DegreeLT d f) : SOS d (fun x => f x ^ 2)
  | add {f g : Word n → ℝ} (hf : SOS d f) (hg : SOS d g) :
      SOS d (fun x => f x + g x)
  | scale {f : Word n → ℝ} {a : ℝ} (h : 0 ≤ a) (hf : SOS d f) :
      SOS d (fun x => a * f x)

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


lemma SOS.sum {f : J → Word n → ℝ} (s : Finset J) (h : ∀ j, SOS d (f j)) :
    SOS d (fun z => ∑ j ∈ s, f j z) :=
  sum_closed _ .zero (fun _ _ => SOS.add) s f h

lemma SOS.avg [Fintype J] {f : J → Word n → ℝ} (h : ∀ j, SOS d (f j)) :
    SOS d (fun z => 𝔼 j, f j z) := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  exact .scale (by positivity) (.sum univ h)

variable [Fintype R] [Fintype J]

theorem gram_sos (H : Word n → Matrix J R ℝ)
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

variable {X Y : Type} [Fintype X] [Fintype Y]
/-- Mean-square Frobenius approximation of a conditioned PSD factor by
a low-degree matrix square, at one cutoff and one dimension. -/
def GramSmooth (G : Gadget X Y) (n r d : ℕ) (ε : ℝ) : Prop :=
  ∀ A : (Fin n → X) → Mat (Fin r), (∀ x, (A x).PosSemidef) → (∀ x, (A x).trace ≤ 1) →
    ∃ (k : ℕ) (H : Pairs n Y → Matrix (Fin k) (Fin r) ℝ),
      (∀ i j, DegreeLT d (fun w => H w i j)) ∧
      energy (density G) (fun w p => smooth G (fun x => flat (A x)) w p -
        flat ((H w)ᴴ * H w) p) ≤ ε ^ 2

theorem corr_gram_sos (G : Gadget X Y) (H : Pairs n Y → Matrix J R ℝ)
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
theorem recover (G : Gadget X Y)
    (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    (hA : ∀ x, (A x).PosSemidef) (hB : ∀ y, (B y).PosSemidef)
    (hM : ∀ x y, (A x * B y).trace ≤ L) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hs : GramSmooth G n r d ε) :
    ∃ q, SOS d q ∧
      (∑ s, |fourier (fun z => profile G (fun x y => (A x * B y).trace) z - q z) s|) ≤
      ε * (r * L) := by
  obtain ⟨A',B',hA',hB',ha,hb,he⟩ := normalize_PSD A B hA hB hM
  obtain ⟨k,H,hH,he'⟩ := hs A' hA' ha
  refine ⟨_,corr_gram_sos G H hH B' hB',?_⟩
  have ht := profile_transfer G (fun x => flat (A' x)) (fun y => rev (B' y))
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

end Balanced.Swap
