import Lifting.Sparse
import Lifting.Sampling.Orthogonal

/-!
# Column space of a joint-support lift

A frequency S uses one factor index per active coordinate. The same left
factor works for every root, so the number of roots does not enter the rank.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset Matrix
open Balanced (Word chi fourier sgn)
open Balanced.Swap (DegreeLT Masks inversion)
open Arbitrary.Sparse (selector)
variable {X Y I J : Type} {n r d : ℕ}

def signTable (G : Gadget X Y) : Matrix X Y ℝ := Matrix.of fun x y => sgn (G.g x y)

lemma rank_of_expansion [Fintype Y] [Fintype I] (M : Matrix X Y ℝ)
    (a : X → I → ℝ) (b : Y → I → ℝ)
    (he : ∀ x y, M x y = ∑ i, a x i * b y i) :
    M.rank ≤ Fintype.card I := by
  let A : Matrix X I ℝ := Matrix.of a
  let B : Matrix I Y ℝ := Matrix.of fun i y => b y i
  have hM : M = A * B := by ext x y; exact he x y
  rw [hM]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem selector_sign_rank : (signTable selector).rank ≤ 2 := by
  let a : Bool × Bool → Bool → ℝ := fun x t => sgn (x.1 ^^ (x.2 && t))
  let b : Bool × Bool → Bool → ℝ := fun y t => if y.2 = t then sgn y.1 else 0
  have h : ∀ x y, signTable selector x y = ∑ t, a x t * b y t := by
    rintro ⟨u,i⟩ ⟨v,j⟩
    cases u <;> cases v <;> cases i <;> cases j <;>
      norm_num [a,b,signTable,selector,sgn,Fintype.sum_bool]
  exact (rank_of_expansion _ a b h).trans (by simp)

variable (G : Gadget X Y)

/-- The amplitude includes the root index in the second private register. -/
def liftedAmplitude (p : J → Word n → ℝ) (c : ℝ) :
    Matrix (Fin n → X) ((Fin n → Y) × J) ℝ :=
  Matrix.of fun x y => c * p y.2 (fun i => G.g (x i) (y.1 i))

private lemma expand_mask (a : X → Fin r → ℝ) (b : Y → Fin r → ℝ)
    (he : ∀ x y, signTable G x y = ∑ i, a x i * b y i)
    (S : Masks n) (x : Fin n → X) (y : Fin n → Y) :
    chi S (fun i => G.g (x i) (y i)) =
      ∑ t : (↥S → Fin r), (∏ i : ↥S, a (x i) (t i)) * (∏ i : ↥S, b (y i) (t i)) := by
  change (∏ i ∈ S, signTable G (x i) (y i)) = _
  rw [prod_subtype (F := inferInstanceAs (Fintype ↥S)) S (fun _ => Iff.rfl)]
  simp only [he, Fintype.prod_sum, ← prod_mul_distrib]

theorem rank_lift [Fintype X] [Fintype Y] [Fintype J]
    (U : Finset (Masks n)) (p : J → Word n → ℝ) (c : ℝ)
    (hp : ∀ i, DegreeLT (d+1) (p i))
    (hu : ∀ i s, s ∉ U → fourier (p i) s = 0) :
    (liftedAmplitude G p c).rank ≤ U.card * (max 2 (signTable G).rank)^d := by
  classical
  obtain ⟨a,b,he,_,_⟩ := orthogonal_factorization (signTable G)
  let r := (signTable G).rank
  let V := U.filter fun s => s.card ≤ d
  let T := Σ S : ↥V, (↥(S.val) → Fin r)
  let A := fun (x : Fin n → X) (t : T) => ∏ i : ↥(t.1.val), a (x i) (t.2 i)
  let B := fun (y : (Fin n → Y) × J) (t : T) =>
    c * fourier (p y.2) t.1.val * ∏ i : ↥(t.1.val), b (y.1 i) (t.2 i)
  refine (rank_of_expansion _ A B ?_).trans ?_
  · rintro x ⟨y,j⟩
    let z : Word n := fun i => G.g (x i) (y i)
    have hv : (∑ S ∈ V, fourier (p j) S * chi S z) = p j z := by
      rw [← inversion (p j) z]
      refine sum_subset (subset_univ _) ?_
      intro s _ hs
      by_cases h : s ∈ U
      · have ht : d+1 ≤ s.card := Nat.lt_of_not_ge (fun h' => hs (mem_filter.mpr ⟨h,h'⟩))
        rw [high_zero (hp j) s ht, zero_mul]
      rw [hu j s h, zero_mul]
    change c * p j z = ∑ t : T, A x t * B (y,j) t
    rw [← hv, sum_subtype V (fun _ => Iff.rfl), Finset.mul_sum, Fintype.sum_sigma]
    refine sum_congr rfl fun s _ => ?_
    unfold z
    rw [expand_mask G a b he, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [A,B]
    ring
  · change Fintype.card (Σ S : ↥V, (↥(S.val) → Fin r)) ≤ U.card * (max 2 r)^d
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _s : ↥V, (max 2 r)^d := by
        refine sum_le_sum fun s _ => ?_
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        exact (Nat.pow_le_pow_left (le_max_right _ _) _).trans
          (Nat.pow_le_pow_right (by omega) (mem_filter.mp s.property).2)
      _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_filter_le _ _)

end Arbitrary.Sampling
