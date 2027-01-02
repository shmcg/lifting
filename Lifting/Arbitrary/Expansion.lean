import Lifting.Arbitrary.PositiveDefs
import Lifting.Balanced.PositiveFourier

/-! Recovery statements and exact expansion by induction on the word length.
All three statements use the uniform conditional distribution on each fibre. -/
noncomputable section
namespace Arbitrary
open Finset
open Balanced (Word weightedMass fourier sgn)
open scoped BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

namespace Signed
open Balanced.Signed (mean_cons)
/-- Split off the first output coordinate before averaging the remaining gadget copies. -/
lemma profile_cons (G : Gadget X Y)
    (M : (Fin (n+1) → X) → (Fin (n+1) → Y) → ℝ) (b : Bool) (z : Word n) :
    profile G M (Fin.cons b z) = profile G (fun x y =>
      𝔼 a, 𝔼 t, M (Fin.cons a x) (Fin.cons t y) * G.dens b a t) z := by
  unfold profile
  rw [mean_cons (n := n)]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mean_cons (n := n)]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  simp only [expect_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

end Signed

open Balanced.Positive
def SignedRecovery (G : Gadget X Y) (l : ℝ) : Prop :=
  ∀ (n : ℕ) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    weightedMass l (profile G (fun x y => u x * v y)) ≤
      √(𝔼 x, u x ^ 2) * √(𝔼 y, v y ^ 2)

def PositiveRecovery (G : Gadget X Y) (γ p : ℝ) : Prop :=
  ∀ (n : ℕ) {ι : Type} [Fintype ι] (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ),
    (∀ i x, 0 ≤ u i x) → (∀ i y, 0 ≤ v i y) →
    (∀ x y, M x y = ∑ i, u i x * v i y) →
    Nonempty (Expansion γ (∑ i, normp p (u i) * normp p (v i)) (profile G M))

def ConicalRecovery (G : Gadget X Y) (r p B : ℝ) : Prop :=
  ∀ (n d : ℕ) {ι : Type} [Fintype ι] (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ),
    (∀ i x, 0 ≤ u i x) → (∀ i y, 0 ≤ v i y) →
    (∀ x y, M x y = ∑ i, u i x * v i y) →
    ∃ q, Conical d q ∧ (∑ s, |fourier (fun z => profile G M z - q z) s|) ≤
      B/r^d * (∑ i, normp p (u i) * normp p (v i))

namespace Positive

lemma profile_sum (G : Gadget X Y) {I : Type} [Fintype I]
    (c : I → ℝ) (A : I → (Fin n → X) → ℝ) (B : I → (Fin n → Y) → ℝ) (z : Word n) :
    profile G (fun x y => ∑ j, c j * (A j x * B j y)) z =
     ∑ j, c j * profile G (fun x y => A j x * B j y) z := by
  simp only [profile, sum_mul, expect_sum_comm, mul_expect, mul_assoc]

lemma prefix_step [Nonempty X] [Nonempty Y] {G : Gadget X Y} {γ p : ℝ} (st : Step G γ p) :
    PrefixStep G.dens γ (fun _ => normp p) (fun _ => normp p) := by
  intro n u v hu hv
  obtain ⟨S⟩ := st (fun (x : Fin n → X) i => u (Fin.cons i x))
    (fun (y : Fin n → Y) j => v (Fin.cons j y)) (fun _ _ => hu _) (fun _ _ => hv _)
  refine ⟨⟨S.I, S.fin, S.a, S.w, S.A, S.B, S.hw, S.hA, S.hB, S.eq, ?_⟩⟩
  intro b
  simpa only [← cons_norm] using S.cost b

lemma expansion [Nonempty X] [Nonempty Y] {G : Gadget X Y} {p γ : ℝ}
    (hp : 1 < p) (hg : 1 < γ) (st : Step G γ p)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion γ (normp p u * normp p v) (profile G (fun x y => u x * v y))) :=
  tensorize_density (zero_lt_one.trans hg).le (zero_norm hp) (zero_norm hp)
    (prefix_step st) u v hu hv

lemma factorization [Nonempty X] [Nonempty Y] {G : Gadget X Y} {p γ : ℝ}
    (hp : 1 < p) (hg : 1 < γ) (st : Step G γ p)
    {ι : Type} [Fintype ι] (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ)
    (hu : ∀ i x, 0 ≤ u i x) (hv : ∀ i y, 0 ≤ v i y)
    (h : ∀ x y, M x y = ∑ i, u i x * v i y) :
    Nonempty (Expansion γ (∑ i, normp p (u i) * normp p (v i)) (profile G M)) := by
  have he : profile G M = fun z => ∑ i, profile G (fun x y => u i x * v i y) z := by
    funext z
    simp only [profile, h, sum_mul, expect_sum_comm]
  rw [he]
  exact combine _ (fun i => profile G (fun x y => u i x * v i y))
    (fun i => expansion hp hg st (u i) (v i) (hu i) (hv i))

end Positive
end Arbitrary
