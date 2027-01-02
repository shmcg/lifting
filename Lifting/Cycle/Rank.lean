module
public import Lifting.Cycle.Expansion
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Real.Sqrt

/-! # Simultaneous weighted recovery from a local scheme

Keep the coefficient of each tensor term through rank decomposition. This gives
both explicit monomial witnesses and bounds for every degree threshold.
-/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open Finset FourBit.Algebra

variable {K : Type*} [Field K]

theorem decompose {U V : Type*} [Fintype U] [Fintype V] (M : Matrix U V K) :
    ∃ (u : Fin M.rank → U → K) (v : Fin M.rank → V → K),
      ∀ x y, M x y = ∑ i, u i x * v i y := by
  classical
  rw [← M.finrank_span_range_col]
  let W := Submodule.span K (Set.range M.col)
  let B := Module.finBasis K W
  let c (y : V) : W := ⟨M.col y, Submodule.subset_span (Set.mem_range_self y)⟩
  refine ⟨fun i => (B i).val, fun i y => B.repr (c y) i, ?_⟩
  intro x y
  have h := congrArg (fun z : W => (z.val : U → K) x) (B.sum_repr (c y))
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, mul_comm] using! h.symm

variable {X Y N J : Type*} [Fintype X] [Fintype Y] [Fintype N] [DecidableEq N]
  [Fintype J] {g : X → Y → Bool} {l : ℝ}

/-- The same weights work for all matrices and all degree thresholds.
A nonzero polynomial of degree e fails to be below d exactly for d ≤ e.
The zero polynomial meets every threshold. -/
def Recovered (g : X → Y → Bool) (b : ℝ) (w : J → ℝ)
    (M : J → Matrix (N → X) (N → Y) K) : Prop :=
  ∃ (a : (N → X) → K) (c : (N → Y) → K),
    (∀ z, profile g a c (fun _ _ => 1) z = 1) ∧
    ∀ j d, ¬ below d (profile g a c (M j)) →
      w j * b ^ d ≤ ∑ i, w i * ((M i).rank : ℝ)

namespace Scheme
variable {S A B T : Type*} {U V I H : Type} [Fintype S] [Fintype T] [Zero T] [DecidableEq T]
  [DecidableEq A] [DecidableEq B] [Fintype U] [Fintype V] [DecidableEq I] [DecidableEq H]
variable (D : Scheme g K l S A B T U V I H)

omit [Fintype X] [Fintype Y] in
theorem poly_below (s : N → S) (k : N → T) {d : ℕ} (h : (support k).card < d) :
    below d (D.poly s k) := by
  have eq : D.poly s k = fun z : Cube N => ∏ n ∈ support k, D.coef (s n) (k n) (z n) := by
    funext z
    unfold poly support
    rw [prod_filter]
    apply prod_congr rfl
    intro n _
    by_cases hn : k n = 0 <;> simp [hn, D.target]
  rw [eq]
  exact prod_below _ (fun n => D.coef (s n) (k n)) h

omit [Fintype X] [Fintype Y] in
/-- A degree obstruction forces a nonzero coefficient with large support. -/
theorem degree_bound (hl : 1 < l) {s : N → S} {c : (N → T) → K} {f : Cube N → K}
    {p C : ℝ} (he : ∀ z, f z = ∑ k, c k * D.poly s k z)
    (hb : ∀ k, c k ≠ 0 → p^2 * l ^ (support k).card ≤ C^2)
    (d : ℕ) (hd : ¬ below d f) : p^2 * l ^ d ≤ C^2 := by
  by_contra! h
  apply hd
  have eq : f = ∑ k, c k • D.poly s k := by
    funext z
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he z
  rw [eq]
  unfold below
  apply Submodule.sum_mem
  intro k _
  by_cases hz : c k = 0
  · rw [hz,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply D.poly_below
  by_contra! hle
  exact h.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl.le hle)
    (sq_nonneg _)).trans (hb k hz))

variable [Nonempty S] [Fintype A] [Fintype B] [Fintype I] [Fintype H]
  [DecidableEq U] [DecidableEq V]

include D in
theorem recover_products (hl : 1 < l) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (u : J → (N → X) → K) (v : J → (N → Y) → K) :
    ∃ (a : (N → X) → K) (b : (N → Y) → K),
      (∀ z, profile g a b (fun _ _ => 1) z = 1) ∧
      ∀ j d, ¬ below d (profile g a b (fun x y => u j x * v j y)) →
        (w j)^2 * l ^ d ≤ (∑ j, w j)^2 := by
  obtain ⟨s,a,b,c,hn,he,hb⟩ := D.expand_products hl w hw u v
  exact ⟨a,b,hn,fun j => D.degree_bound hl (he j) (hb j)⟩

theorem expand_matrices (hl : 1 < l) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (M : J → Matrix (N → X) (N → Y) K) :
    ∃ (s : N → S) (a : (N → X) → K) (b : (N → Y) → K) (c : J → (N → T) → K),
      (∀ z, profile g a b (fun _ _ => 1) z = 1) ∧
      (∀ j z, profile g a b (M j) z = ∑ k, c j k * D.poly s k z) ∧
      ∀ j k, c j k ≠ 0 → (w j)^2 * l ^ (support k).card ≤ (∑ j, w j * (M j).rank)^2 := by
  classical
  choose u v uv using fun j => decompose (M j)
  let F := Σ j : J, Fin (M j).rank
  obtain ⟨s,a,b,c,hn,he,hb⟩ := D.expand_products hl (fun t : F => w t.1)
    (fun t => hw t.1) (fun t => u t.1 t.2) (fun t => v t.1 t.2)
  refine ⟨s,a,b,fun j k => ∑ i, c ⟨j,i⟩ k,hn,?_,?_⟩
  · intro j z
    have eq : (M j : (N → X) → (N → Y) → K) =
        fun x y => ∑ i, u j i x * v j i y := funext fun x => funext fun y => uv j x y
    rw [eq, profile_sum g a b (fun i x y => u j i x * v j i y)]
    simp_rw [fun i => he ⟨j,i⟩ z]
    rw [sum_comm]
    simp [sum_mul]
  · intro j k h
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
    simpa [F,Fintype.sum_sigma,mul_comm] using hb ⟨j,i⟩ k hi

include D in
theorem weightedRank (hl : 1 < l) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (M : J → Matrix (N → X) (N → Y) K) : Recovered g (√l) w M := by
  obtain ⟨s,a,b,c,hn,he,hb⟩ := D.expand_matrices hl w hw M
  refine ⟨a,b,hn,fun j d hd => ?_⟩
  apply le_of_sq_le_sq _ (sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _))
  rw [mul_pow, ← pow_mul, Nat.mul_comm d, pow_mul, Real.sq_sqrt (zero_le_one.trans hl.le)]
  exact D.degree_bound hl (he j) (hb j) d hd

end Scheme
end AlgebraicCycle
