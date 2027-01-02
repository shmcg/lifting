module

public import Lifting.Balanced.Smooth.Polar
public import Lifting.Balanced.Smooth.Scales

@[expose] public section

/-!
# Iterated polar correction

The output alphabet is fixed throughout the interior of the switching chain.
The frame row spaces may vary between steps. This module assumes the positive
linear transition, Gram conservation, and the two-step estimates at the cutoffs.
A single corrected input frame works for all output words at once.
-/

namespace SmoothLift.Iteration
open Matrix SmoothLift.Scales
open scoped MatrixOrder
noncomputable section

variable {α n : Type*} [Fintype n] [DecidableEq n]
variable {J : ℕ → Type*} [∀ i, Fintype (J i)]
variable {Z : ℕ → Type*} [∀ i, Fintype (Z i)]

def exponent (m : ℕ) (B : ℝ) (i : ℕ) : ℝ :=
  (e m i)^2 * P m B i * min 1 (k m (i+1) * (1 / k m i + 4))

lemma δ_pays {m i : ℕ} (hi : i ≤ m) {B : ℝ} (hB : 2048 ≤ B) :
    Real.exp (-exponent m B i) ≤ (δ i)^2 := by
  refine le_trans (Real.exp_le_exp.mpr ?_) (correction_tail i)
  rw [neg_mul]
  exact neg_le_neg (correction_exponent m i hi hB)

/-- Pointwise Gram matrix of a frame. -/
def gram {j : Type*} [Fintype j] (F : α → Matrix j n ℝ) : α → Matrix n n ℝ :=
  fun x => (F x)ᴴ * F x

/-- Abstract sequence of cuts. Conservation is an equality for every input. -/
structure Chain (α n : Type*) [Fintype n] [DecidableEq n]
    (J Z : ℕ → Type*) [∀ i, Fintype (J i)] [∀ i, Fintype (Z i)] where
  U : ℕ → α → Matrix n n ℝ
  K : ℕ → (α → Matrix n n ℝ) →ₗ[ℝ] (α → Matrix n n ℝ)
  C : ∀ i, (α → Matrix (J i) n ℝ) →ₗ[ℝ] (α → Matrix (J (i+1)) n ℝ)
  R : ∀ i, (α → Matrix (J i) n ℝ) →ₗ[ℝ] (α → Matrix (Z i) n ℝ)
  pos : ∀ i x, (U i x).PosDef
  mono : ∀ i, Monotone (K i)
  evolve : ∀ i, K i (U i) = U (i+1)
  split : ∀ i G, K i (gram G) = gram (C i G) + gram (R i G)

namespace Chain
variable (s : Chain α n J Z)

/-- One common choice of corrected frame suffices for all output words. -/
lemma advance (i : ℕ) (F : α → Matrix (J i) n ℝ)
    (hhi : gram F ≤ s.U i)
    (hlo : s.U i - gram F ≤ δ i • s.U i)
    (htail : gram (s.R i F) ≤ (δ i)^2 • s.U (i+1)) :
    ∃ V : α → Matrix (J i) n ℝ, gram V = s.U i ∧
      gram (s.C i V) ≤ s.U (i+1) ∧
      s.U (i+1) - gram (s.C i V) ≤ δ (i+1) • s.U (i+1) := by
  have hsub (x : α) : (1-δ i) • s.U i x ≤ (F x)ᴴ * F x := by
    rw [sub_smul, one_smul, sub_le_comm]
    exact hlo x
  have hδ : δ i < 1 := by linarith [(delta_bounds i).2]
  choose V he hd using fun x => Polar.correct (F x) (s.pos i x) hδ (hsub x) (hhi x)
  have he' : gram V = s.U i := funext he
  have hcons := s.split i V
  rw [he', s.evolve] at hcons
  have hres : s.U (i+1) - gram (s.C i V) = gram (s.R i V) := by
    rw [hcons, add_sub_cancel_left]
  have hm : gram (V-F) ≤ (δ i)^2 • s.U i := fun x => hd x
  have h := s.mono i hm
  rw [s.split, map_smul, s.evolve] at h
  have hRF : gram (s.R i (V-F)) ≤ (δ i)^2 • s.U (i+1) :=
    le_trans (le_add_of_nonneg_left
      (fun x => (posSemidef_conjTranspose_mul_self _).nonneg)) h
  refine ⟨V, he', sub_nonneg.mp ?_, ?_⟩
  · rw [hres]
    exact fun x => (posSemidef_conjTranspose_mul_self _).nonneg
  · rw [hres, delta_next]
    intro x
    have hsum := (Polar.gram_add (s.R i (V-F) x) (s.R i F x)).trans
      (add_le_add (add_le_add (hRF x) (hRF x)) (add_le_add (htail x) (htail x)))
    rw [← Pi.add_apply, ← map_add, sub_add_cancel] at hsum
    refine hsum.trans_eq ?_
    simp only [Pi.smul_apply]
    module

/-- At step i, the transfer bound on the previous cut suffices to pay for
discarding the new tail. -/
lemma pay {m i : ℕ} (hi : i ≤ m) {B : ℝ} (hB : 2048 ≤ B)
    {F : α → Matrix (J i) n ℝ}
    (h : gram (s.R i F) ≤ Real.exp (-exponent m B i) • s.U (i+1)) :
    gram (s.R i F) ≤ (δ i)^2 • s.U (i+1) := by
  apply le_trans h
  intro x
  simp only [Pi.smul_apply]
  rw [Matrix.le_iff, ← sub_smul]
  exact (s.pos _ _).posSemidef.smul (sub_nonneg.mpr (δ_pays hi hB))

/-- All m+1 correction steps. The input to the final projection is the
last retained cut, with Gram deficit at most 8^(-2^(m+1))/4 times the
target. The preceding frame is exact, as needed for the degree estimate.
The assumptions on tails are precisely where conditional transfer enters. -/
theorem corrected (m : ℕ) {B : ℝ} (hB : 2048 ≤ B)
    (F : α → Matrix (J 0) n ℝ)
    (hhi : gram F ≤ s.U 0)
    (hlo : s.U 0 - gram F ≤ (1/32 : ℝ) • s.U 0)
    (hfirst : gram (s.R 0 F) ≤ Real.exp (-exponent m B 0) • s.U 1)
    (htransfer : ∀ i, i < m → ∀ V : α → Matrix (J i) n ℝ, gram V = s.U i →
      gram (s.R (i+1) (s.C i V)) ≤
        Real.exp (-exponent m B (i+1)) • s.U (i+2)) :
    ∃ V : α → Matrix (J m) n ℝ, gram V = s.U m ∧
      gram (s.C m V) ≤ s.U (m+1) ∧
      s.U (m+1) - gram (s.C m V) ≤
        ((1/8 : ℝ) ^ (2^(m+1) : ℕ) / 4) • s.U (m+1) := by
  have aux (i : ℕ) (hi : i ≤ m) :
      ∃ V : α → Matrix (J i) n ℝ, gram V = s.U i ∧
        gram (s.C i V) ≤ s.U (i+1) ∧
        s.U (i+1) - gram (s.C i V) ≤ δ (i+1) • s.U (i+1) := by
    induction i with
    | zero =>
      exact s.advance 0 F hhi (by rw [delta_zero]; exact hlo)
        (s.pay hi hB (F := F) hfirst)
    | succ i ih =>
      obtain ⟨V, he, h₁, h₂⟩ := ih (Nat.le_of_succ_le hi)
      exact s.advance (i+1) (s.C i V) h₁ h₂
        (s.pay hi hB (F := s.C i V) (htransfer i hi V he))
  exact aux m le_rfl

end Chain
end
end SmoothLift.Iteration
