module

public import Lifting.FourBit.Gadget
public import Lifting.FourBit.Algebra.AlgebraRecovery
public import Lifting.Cycle.Lifting

/-! The simultaneous weighted rank theorem and its application to search relations. -/

@[expose] public section
noncomputable section
namespace FourBit.Algebra
open Finset
variable {K X A N : Type*} [Field K] [Fintype X] [Fintype N] [DecidableEq N] [Fintype A]

theorem rank_decompose (M : Matrix X X K) :
    ∃ (u v : Fin M.rank → X → K), ∀ x y, M x y = ∑ i, u i x * v i y :=
  AlgebraicCycle.decompose M

theorem recover_add (a b : Word N → K) (f : A → Word N → Word N → K) (z : Cube N) :
    recover a b (fun x y => ∑ i, f i x y) z = ∑ i, recover a b (f i) z :=
  AlgebraicCycle.profile_sum G a b f z

/-- Theorem 1.1 in squared form. The witness is a sum of explicit shifted
multilinear monomials. Width counts the number of distinct variables present. -/
theorem weightedRank {l : ℝ} (hl : 1 < l) (he : l^6 = l+1)
    (w : A → ℝ) (hw : ∀ j, 0 ≤ w j) (M : A → Matrix (Word N) (Word N) K) :
    ∃ (a b : Word N → K) (c : A → Term N → K),
      (∀ z, recover a b (fun _ _ => 1) z = 1) ∧
      (∀ j z, recover a b (M j) z =
        ∑ k : Term N, c j k *
          ∏ n ∈ univ.filter (fun n => 2 ≤ k n), ((bit (z n) : K) - 1)) ∧
      ∀ j k, c j k ≠ 0 →
        (w j)^2 * l ^ width k ≤ (∑ j, w j * (M j).rank)^2 := by
  obtain ⟨s,a,b,c,hn,hexp,hb⟩ := (scheme K hl he).expand_matrices hl w hw M
  refine ⟨a,b,fun j k => c j k * coeff s k,hn,?_,?_⟩
  · intro j z
    simpa only [poly_eq, mul_assoc] using hexp j z
  · intro j k hk
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl.le (width_le k))
      (sq_nonneg _)).trans (hb j k (left_ne_zero_of_mul hk))

/-- A field tiling of the lifted relation has rank sum at least (√ℓ)^d.
The inequality is squared to avoid real square root conventions. -/
theorem tilingLift {l : ℝ} (hl : 1 < l) (he : l^6 = l+1)
    {R : Cube N → A → Prop} {d : ℕ} (hd : hard K R d)
    (M : A → Matrix (Word N) (Word N) K)
    (norm : ∀ x y, ∑ j, M j x y = 1)
    (valid : ∀ j x y, ¬ R (pi x y) j → M j x y = 0) :
    l ^ d ≤ (∑ j, ((M j).rank : ℝ))^2 := by
  have hr := AlgebraicCycle.rank_sum hd id M norm
    (fun j x y hn => by_contra fun h => hn (valid j x y h))
    ((scheme K hl he).weightedRank hl _ (fun _ => zero_le_one) M)
  have hs := pow_le_pow_left₀ (by positivity) hr 2
  rwa [← pow_mul, Nat.mul_comm d, pow_mul, Real.sq_sqrt (zero_lt_one.trans hl).le] at hs

/-- Row and column encodings used by the analytic recovery files. -/
def rowCode : Fin 4 ≃ Pair where
  toFun := ![(true,true),(true,false),(false,true),(false,false)]
  invFun x := if x.1 then (if x.2 then 0 else 1) else (if x.2 then 2 else 3)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro ⟨x,y⟩; cases x <;> cases y <;> rfl

def colCode : Fin 4 ≃ Pair where
  toFun := ![(false,true),(true,true),(true,false),(false,false)]
  invFun x := if x.1 then (if x.2 then 1 else 2) else (if x.2 then 0 else 3)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro ⟨x,y⟩; cases x <;> cases y <;> rfl

theorem gadgetAgreement (x y : Fin 4) :
    G (rowCode x) (colCode y) = SOSLift.Gadget.bit x y := by
  fin_cases x <;> fin_cases y <;> rfl

end FourBit.Algebra
