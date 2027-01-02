module

public import Lifting.FourBit.Algebra.Algebra
public import Lifting.Cycle.Expansion

/-! # Algebraic recovery on the four-bit selector

Use the same projection and expansion as the cycle argument. The four-line
identity has its own marginal weights and only terms 2 and 3 depend on the output.
-/

@[expose] public section
noncomputable section
namespace FourBit.Algebra
open Finset

/-- The local four-bit expansion uses the full input alphabets on both sides. -/
def scheme (K : Type*) [Field K] {l : ℝ} (hl : 1 < l) (he : l^6 = l+1) :
    AlgebraicCycle.Scheme G K l Sample Bool Pair R Pair Pair R Bool where
  wt := wt l
  pos := wt_pos hl
  left := Prod.fst
  right := col
  row _ := id
  col _ := id
  ri s := ri s.2
  ci s := ci s.2
  μ := μ l
  ν := ν l
  row_law := row_law l
  col_law := col_law he
  gain := gain hl
  e := e
  ed := ed
  h := h
  hd := hd
  e_dual := e_dual
  h_dual := h_dual
  lm := leftMask
  rm := rightMask
  coef s k z := coef s.2 k * shift k z
  target := by intro s z; simp [coef, shift]
  identity := fourLines

variable {N J K : Type*} [Field K] [Fintype N] [DecidableEq N] [Fintype J]

abbrev Word (N : Type*) := N → Pair
abbrev Test (N : Type*) := N → Sample
abbrev Term (N : Type*) := N → R
abbrev pi (x y : Word N) := AlgebraicCycle.word G x y
abbrev recover (a b : Word N → K) := AlgebraicCycle.profile G a b

/-- The common profile has the original four-bit fiber-sum formula. -/
theorem recover_eq (a b : Word N → K) (M : Word N → Word N → K) (z : Cube N) :
    recover a b M z = ∑ x, ∑ y, (if pi x y = z then a x * b y else 0) * M x y := by
  simp only [recover, AlgebraicCycle.profile, pi, mul_ite, ite_mul, mul_zero, zero_mul, mul_assoc]

def coeff (s : Test N) (k : Term N) : K := ∏ n, coef (s n).2 (k n)
def width (k : Term N) := (univ.filter (fun n => 2 ≤ k n)).card

omit [DecidableEq N] in
theorem width_le (k : Term N) : width k ≤ (AlgebraicCycle.Scheme.support k).card :=
  card_le_card (monotone_filter_right univ fun _ _ h =>
    ne_of_gt (lt_of_lt_of_le (by decide : (0:R) < 2) h))

omit [DecidableEq N] in
theorem poly_eq {l : ℝ} (hl : 1 < l) (he : l^6 = l+1) (s : Test N) (k : Term N) (z : Cube N) :
    (scheme K hl he).poly s k z =
      coeff s k * ∏ n ∈ univ.filter (fun n => 2 ≤ k n), ((bit (z n) : K) - 1) := by
  change (∏ n, (coef (s n).2 (k n) : K) * shift (k n) (z n)) = _
  simp only [prod_mul_distrib, shift, coeff, prod_filter, ← not_lt, ite_not]

/-- For any finite list of row and column factors over any field, one common
rank-one weighting sums to one on every fiber. Each recovered factor is an
explicit sum of shifted multilinear monomials. A nonzero term of width d in
factor j forces wⱼ² ℓ^d ≤ (∑ w)². The positive root ℓ exists by `root`. -/
theorem algebraicRecovery {l : ℝ} (hl : 1 < l) (he : l^6 = l+1)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (u v : J → Word N → K) :
    ∃ (a b : Word N → K) (c : J → Term N → K),
      (∀ z, recover a b (fun _ _ => 1) z = 1) ∧
      (∀ j z, recover a b (fun x y => u j x * v j y) z =
        ∑ k : Term N, c j k *
          ∏ n ∈ univ.filter (fun n => 2 ≤ k n), ((bit (z n) : K) - 1)) ∧
      ∀ j k, c j k ≠ 0 → (w j)^2 * l ^ width k ≤ (∑ j, w j)^2 := by
  obtain ⟨s,a,b,c,hn,hexp,hb⟩ := (scheme K hl he).expand_products hl w hw u v
  refine ⟨a,b,fun j k => c j k * coeff s k,hn,?_,?_⟩
  · intro j z
    simpa only [poly_eq, mul_assoc] using hexp j z
  · intro j k hk
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl.le (width_le k))
      (sq_nonneg _)).trans (hb j k (left_ne_zero_of_mul hk))

end FourBit.Algebra
