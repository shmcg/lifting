import Lifting.Analytic.InfoMarginal

/-! Conditioning on two finite labels. Each label fixes both the player's
likelihood factor and its unnormalized marginal under the posterior. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped Classical BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ}

structure Label {A : Type} (u r : A → ℝ) (I : Type) where
  tag : A → I
  val : I → ℝ
  mass : I → ℝ
  nn : ∀ i, 0 ≤ val i
  mnn : ∀ i, 0 ≤ mass i
  onTag : ∀ x, val (tag x) = u x
  mTag : ∀ x, mass (tag x) = r x

namespace Label
variable {A I : Type} {u r : A → ℝ} (L : Label u r I)

def hit (i : I) (x : A) : ℝ := if L.tag x = i then 1 else 0

lemma hit_cases (i : I) (x : A) : L.hit i x = 0 ∨ L.hit i x = 1 := by
  unfold hit
  split <;> simp

lemma hit_nn (i : I) (x : A) : 0 ≤ L.hit i x := by
  rcases L.hit_cases i x with h|h <;> simp [h]

lemma hit_le (i : I) (x : A) : L.hit i x ≤ 1 := by
  rcases L.hit_cases i x with h|h <;> simp [h]

lemma hit_val (i : I) (x : A) : L.val i * L.hit i x = u x * L.hit i x := by
  unfold hit
  split
  · rename_i h; rw [← h,L.onTag]
  · simp

lemma hit_mass [Fintype A] (i : I) :
    (𝔼 x, L.hit i x) * L.mass i = 𝔼 x, r x * L.hit i x := by
  rw [expect_mul]
  refine expect_congr rfl fun x _ => ?_
  unfold hit
  split
  · rename_i h; rw [← h,L.mTag]; ring
  · simp

lemma mass_bound [Fintype A] (i : I) : (𝔼 x, L.hit i x) * L.mass i ≤ 𝔼 x, r x := by
  rw [L.hit_mass]
  apply expect_le_expect
  intro x _
  have hr : 0 ≤ r x := by rw [← L.mTag x]; exact L.mnn _
  exact mul_le_of_le_one_right hr (L.hit_le i x)

end Label

variable {I J : Type} [Fintype I] [Fintype J] {G : Gadget X Y} {z : Word n}
variable {u : (Fin n → X) → ℝ} {v : (Fin n → Y) → ℝ}
variable (A : Label u (rowMass G z (fun x y => u x * v y)) I)
    (B : Label v (colMass G z (fun x y => u x * v y)) J)

def rect (q : I × J) := profile G (fun x y => A.hit q.1 x * B.hit q.2 y)

omit [Fintype I] [Fintype J] in
lemma rect_le (q : I × J) :
    (A.val q.1 * B.val q.2) * rect A B q z ≤ (𝔼 x, A.hit q.1 x) * A.mass q.1 ∧
    (A.val q.1 * B.val q.2) * rect A B q z ≤ (𝔼 y, B.hit q.2 y) * B.mass q.2 := by
  let M := fun x y => u x * v y
  have hM (x y) : 0 ≤ M x y := by
    unfold M
    rw [← A.onTag x,← B.onTag y]
    exact mul_nonneg (A.nn _) (B.nn _)
  have he : (A.val q.1 * B.val q.2) * rect A B q z =
     profile G (fun x y => M x y * (A.hit q.1 x * B.hit q.2 y)) z := by
    simp only [rect,profile,mul_expect]
    refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
    unfold M
    rw [← mul_assoc, mul_mul_mul_comm (A.val q.1) (B.val q.2),
        A.hit_val, B.hit_val,mul_mul_mul_comm (u x) (A.hit q.1 x)]
  rw [he,A.hit_mass,B.hit_mass, ← rows G z M (A.hit q.1), ← cols G z M (B.hit q.2)]
  constructor
  · apply profile_mono
    exact fun x y => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (A.hit_nn _ x) (B.hit_le _ y)) (hM x y)
  · apply profile_mono
    exact fun x y => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (B.hit_nn _ y) (A.hit_le _ x)) (hM x y)

lemma rect_sum (d : I × J → ℝ) (w : Word n) :
    (∑ q, d q * ((A.val q.1 * B.val q.2) * rect A B q w)) =
      profile G (fun x y => u x * v y * d (A.tag x, B.tag y)) w := by
  simp only [rect,profile,mul_expect,← expect_sum_comm]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  rw [sum_eq_single_of_mem (A.tag x,B.tag y) (mem_univ _)]
  · simp only [Label.hit,ite_true, A.onTag, B.onTag]; ring
  · rintro ⟨i,j⟩ _ hn
    by_cases h : A.tag x = i
    · have h' : B.tag y ≠ j := fun hh => hn (Prod.ext h.symm hh.symm)
      simp [Label.hit,h']
    · simp [Label.hit,h]

lemma rect_eq (w : Word n) :
    profile G (fun x y => u x * v y) w =
      ∑ q : I × J, A.val q.1 * B.val q.2 * rect A B q w := by
  simpa only [one_mul,mul_one] using (rect_sum A B (fun _ => 1) w).symm

lemma rect_info :
    internal G z (fun x y => u x * v y) =
      ∑ q : I × J, incline (A.val q.1 * B.val q.2) (A.mass q.1) (B.mass q.2) *
        (A.val q.1 * B.val q.2 * rect A B q z) := by
  rw [internal_eq, rect_sum A B (fun q => incline (A.val q.1 * B.val q.2)
    (A.mass q.1) (B.mass q.2))]
  simp only [A.onTag, B.onTag, A.mTag, B.mTag]

end Pointwise
