import Lifting.Balanced.Positive
import Lifting.Balanced.Expansion
import Lifting.Balanced.Pairing
import Lifting.Balanced.SignedParity

/-!
# Exact positive recovery for finite balanced sign gadgets

The same positive expansion is valid for all output words. Its pointwise cost
is bounded by the sum of the products of the factor norms, for every finite
nonnegative factorization. The converse already holds on Boolean rectangles.
-/
noncomputable section
namespace Balanced
open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
namespace Positive

lemma combine {γ : ℝ} {ι : Type} [Fintype ι] (C : ι → ℝ) (f : ι → Word n → ℝ)
    (H : ∀ i, Nonempty (Expansion γ (C i) (f i))) :
    Nonempty (Expansion γ (∑ i, C i) (fun z => ∑ i, f i z)) := by
  let E := fun i => Classical.choice (H i)
  let : ∀ i : ι, Fintype (E i).I := fun i => (E i).fin
  refine ⟨⟨(Σ i : ι, (E i).I), inferInstance, fun j => (E j.1).s j.2,
    fun j => (E j.1).c j.2, fun j => (E j.1).nn j.2, ?_, ?_⟩⟩
  · intro z
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => (E i).eq z
  · intro z
    rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => (E i).price z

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

/-- A single free bit annihilates the top Fourier coefficient. -/
lemma top_zero (s : Pattern n) {i : Fin n} (hi : s i = none) :
    fourier (cube s) univ = 0 := by
  simp only [fourier, cube, chi, ← prod_mul_distrib]
  rw [Signed.tensorMean (fun j b => lit (s j) b * sgn b)]
  apply prod_eq_zero (mem_univ i)
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, hi]
  norm_num [lit, sgn]

lemma cube_nn (s : Pattern n) (z : Word n) : 0 ≤ cube s z :=
  prod_nonneg fun _ _ => lit_nn _ _

lemma top_cube (s : Pattern n) {γ : ℝ} (hg : 0 ≤ γ) :
    γ^n * fourier (cube s) univ ≤ 𝔼 z, γ^(width s) * cube s z := by
  by_cases hf : ∃ i, s i = none
  · obtain ⟨i,hi⟩ := hf
    rw [top_zero s hi, mul_zero]
    exact expect_nonneg fun _ _ => mul_nonneg (pow_nonneg hg _) (cube_nn _ _)
  have hwidth : width s = n := by
    push Not at hf
    simp [width, width1, hf]
  rw [hwidth, fourier, mul_expect]
  apply expect_le_expect
  intro z _
  have hchi : chi univ z ≤ 1 := by
    have hsq : (chi univ z)^2 = 1 := by
      rw [chi, ← prod_pow]
      apply prod_eq_one
      intro i _
      cases z i <;> norm_num [sgn]
    nlinarith
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (cube_nn _ _) hchi) (pow_nonneg hg _)

theorem top_bound {γ C : ℝ} {f : Word n → ℝ}
    (E : Expansion γ C f) (hg : 0 ≤ γ) :
    γ^n * fourier f univ ≤ C := by
  let := E.fin
  have he : fourier f univ = ∑ i, E.c i * fourier (cube (E.s i)) univ := by
    simp only [fourier, E.eq, sum_mul, expect_sum_comm, mul_expect, mul_assoc]
  rw [he, mul_sum]
  refine le_trans ?_ (show (𝔼 z, ∑ i, γ ^ width (E.s i) * (E.c i * cube (E.s i) z)) ≤ C by
    exact (expect_le_expect (s := univ) (fun z _ => E.price z)).trans_eq
      (Fintype.expect_const _))
  rw [expect_sum_comm]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (top_cube _ hg) (E.nn i)) ?_
  rw [mul_expect]
  exact le_of_eq (expect_congr rfl fun _ _ => mul_left_comm _ _ _)

lemma boolean_norm {α : Type} [Fintype α] [Nonempty α] (u : α → ℝ)
    (hu : ∀ x, u x = 0 ∨ u x = 1) {p : ℝ} (hp : 1 < p) : normp p u ≤ 1 := by
  have hp' : 0 < p := by linarith
  apply Real.rpow_le_one (expect_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
    _ (by positivity)
  refine le_trans (expect_le_expect (g := fun _ => 1) ?_) (Fintype.expect_const _).le
  intro i _
  rcases hu i with h|h <;> simp [h, Real.zero_rpow hp'.ne']

end Positive
open Balanced.Positive

def PositiveRecovery (G : Gadget X Y) (γ p : ℝ) : Prop :=
  ∀ (n : ℕ) {ι : Type} [Fintype ι] (M : (Fin n → X) → (Fin n → Y) → ℝ)
    (u : ι → (Fin n → X) → ℝ) (v : ι → (Fin n → Y) → ℝ),
    (∀ i x, 0 ≤ u i x) → (∀ i y, 0 ≤ v i y) →
    (∀ x y, M x y = ∑ i, u i x * v i y) →
    Nonempty (Expansion γ (∑ i, normp p (u i) * normp p (v i)) (profile G M))

theorem exists_positive_iff_rank [Nonempty X] [Nonempty Y] (G : Gadget X Y) :
    (∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ PositiveRecovery G γ p) ↔
    2 ≤ (Matrix.of G.g).rank := by
  rw [← not_factorable_iff_rank]
  constructor
  · rintro ⟨p,γ,hp,_,hg,H⟩ hf
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt 4 hg
    have hn' : 0 < n := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hn)
    obtain ⟨u,v,hu,hv,_,_,_,he⟩ := parity_rectangle G hf hn'
    obtain ⟨E⟩ := H n (fun x y => u x * v y) (fun _ : Unit => u) (fun _ => v)
      (fun _ x => by rcases hu x with h|h <;> simp [h])
      (fun _ y => by rcases hv y with h|h <;> simp [h]) (by simp)
    have ht := top_bound E (by linarith)
    simp only [he, Fintype.sum_unique] at ht
    have hb : normp p u * normp p v ≤ 1 :=
      (mul_le_of_le_one_left (Real.rpow_nonneg (expect_nonneg (fun _ _ =>
        Real.rpow_nonneg (abs_nonneg _) _)) _) (boolean_norm u hu hp)).trans (boolean_norm v hv hp)
    linarith
  · intro hf
    obtain ⟨κ,hκ,hl,⟨P⟩⟩ := G.hasPairing hf
    obtain ⟨p,γ,hp,hp',hg,S⟩ := step_of_pairing hκ hl P
    exact ⟨p, γ, hp, hp', hg, fun _ _ _ => factorization hp hg S⟩

end Balanced
