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

lemma expansion [Nonempty X] [Nonempty Y] {G : Gadget X Y} {p γ : ℝ}
    (hp : 1 < p) (hg : 1 < γ) (st : Step G γ p)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion γ (normp p u * normp p v) (profile G (fun x y => u x * v y))) := by
  induction n with
  | zero =>
    let x₀ : Fin 0 → X := default
    let y₀ : Fin 0 → Y := default
    rw [zero_norm hp u hu x₀, zero_norm hp v hv y₀]
    refine ⟨⟨Unit, inferInstance, fun _ => Fin.elim0, fun _ => u x₀ * v y₀,
      fun _ => mul_nonneg (hu _) (hv _), ?_, ?_⟩⟩
    · intro z
      simp [profile, cube, x₀, y₀]
    · intro z
      simp [width, cube]
  | succ n ih =>
    let U := fun (x : Fin n → X) a => u (Fin.cons a x)
    let V := fun (y : Fin n → Y) b => v (Fin.cons b y)
    obtain ⟨S⟩ := st U V (fun _ _ => hu _) (fun _ _ => hv _)
    let := S.fin
    let E := fun i => Classical.choice (ih (S.A i) (S.B i) (S.hA i) (S.hB i))
    let : ∀ i : S.I, Fintype (E i).I := fun i => (E i).fin
    refine ⟨⟨(Σ i : S.I, (E i).I), inferInstance,
      fun j => Fin.cons (S.a j.1) ((E j.1).s j.2),
      fun j => S.w j.1 * (E j.1).c j.2, fun j => mul_nonneg (S.hw _) ((E j.1).nn _),
      ?_, ?_⟩⟩
    · intro z
      obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
      change profile G _ (Fin.cons b t) = _
      rw [Signed.profile_cons]
      change profile G (fun x y => 𝔼 a, 𝔼 r, U x a * V y r * G.dens b a r) t = _
      simp_rw [S.eq b]
      rw [profile_sum, Fintype.sum_sigma]
      apply sum_congr rfl
      intro i _
      rw [(E i).eq, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change _ = _ * cube _ (Fin.cons b t)
      rw [cube_cons]
      ring
    · intro z
      obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
      rw [cons_norm, cons_norm, Fintype.sum_sigma]
      refine le_trans ?_ (S.cost b)
      apply sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left ((E i).price t)
        (mul_nonneg (pow_nonneg (show 0 ≤ γ by linarith) (width1 (S.a i)))
          (mul_nonneg (S.hw i) (lit_nn (S.a i) b)))
      refine le_trans (le_of_eq ?_) h
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change _ * (_ * cube _ (Fin.cons b t)) = _
      rw [cube_cons, width_cons, pow_add]
      ring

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
