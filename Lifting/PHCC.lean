module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Dist
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Probabilistic degree lifting and the communication polynomial hierarchy

This module keeps the declaration names from the Lean companion to
*Probabilistic Degree Lifting and the Communication Polynomial Hierarchy*.

* `PHCC.intersection_classification` characterizes symmetric AND lifts in
  communication PH by polynomial-size AC⁰ circuits for the outer family.
* `PHCC.corollary_3` gives the second-level and maximum-influence criteria.
* `PHCC.intersection_lifting` and `PHCC.quantitative_lifting` give the
  probabilistic degree bounds for intersection and general gadgets.

The tensor price properties enter through the explicit hypothesis
`PHCC.Geometry p`. See the repository README for the scope of the results
and `CheckPHCC.lean` for the companion's axiom checks.
-/

@[expose] public section

/-! ## PHCC -/
section PartPHCC

/- Section 2. Prices are allowed to be minus infinity, in particular for
the zero matrix. The only geometric input is the explicit PriceRules hypothesis. -/
namespace PHCC

noncomputable section
open Real

variable {ι F : Type*} [Fintype ι] [Field F]

def supportCount (A : Matrix ι ι F) : ℕ := by
  classical
  exact (Finset.univ.filter fun ij : ι × ι => A ij.1 ij.2 ≠ 0).card

def axisPrice (n : ℕ) (u : ℝ) : WithBot ℝ :=
  if n = 0 then ⊥ else ↑(u * Real.logb 2 n)

structure PriceRules (m : ℝ) (K : Matrix ι ι F)
    (P : Matrix ι ι F → ℝ → ℝ → WithBot ℝ) : Prop where
  split : ∀ A u v a b, 0 ≤ u → 0 ≤ v → 0 ≤ a → 0 ≤ b →
    P A (u+a) (v+b) ≤ P A u v + P A a b
  support : ∀ A u, 0 ≤ u → P A u 0 = axisPrice (supportCount A) u
  rank : ∀ A v, 0 ≤ v → P A 0 v = axisPrice A.rank v
  upper : ∀ A u v, 0 ≤ u → 0 ≤ v → P A u v ≤ ↑(m * (u + √(u^2 + v^2)))
  attained : ∀ u v, 0 ≤ u → 0 ≤ v → P K u v = ↑(m * (u + √(u^2 + v^2)))
  sum : ∀ A B u v, 0 ≤ u → 0 ≤ v →
    P (A+B) u v ≤ max (P A u v) (P B u v) + ↑(u+v)

private lemma axis_le {n : ℕ} {u t : ℝ} (hu : 0 ≤ u) (hn : (n : ℝ) ≤ (2:ℝ)^t) :
    axisPrice n u ≤ ↑(u*t) := by
  unfold axisPrice
  split
  · exact bot_le
  · apply WithBot.coe_le_coe.mpr
    apply mul_le_mul_of_nonneg_left _ hu
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mpr hn

/-- Rigidity for a matrix attaining the extremal price. The support bound
is the allowed fraction times the number 2^(2m) of entries. -/
theorem price_rigidity {m H : ℝ} {K : Matrix ι ι F}
    {P : Matrix ι ι F → ℝ → ℝ → WithBot ℝ} (rules : PriceRules m K P)
    (hH : 1 ≤ H) (hrange : H ≤ m/64) (A : Matrix ι ι F)
    (herr : (supportCount (K-A) : ℝ) ≤ (2:ℝ)^(2*m-32*H)) :
    (2:ℝ)^√(m*H) < (A.rank : ℝ) := by
  by_contra! hr
  have hm : 0 < m := by linarith
  have hp : 0 < H := by linarith
  let v := 4 * √(H/m)
  have hv : 0 ≤ v := by unfold v; positivity
  have hsq : m*v^2 = 16*H := by
    unfold v
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hv2 : v^2 ≤ 1/4 := by
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith
  have hvsmall : v ≤ 1/2 := by nlinarith
  have hprod : v*√(m*H) = 4*H := by
    unfold v
    rw [mul_assoc, ← Real.sqrt_mul (by positivity),
      show H/m*(m*H) = H^2 by field_simp, Real.sqrt_sq hp.le]
  have hlo : 1+7/16*v^2 ≤ √(1+v^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_le_mul_of_nonneg_right hv2 (sq_nonneg v), sq_nonneg v]
  have hhi : √((1/2)^2+v^2) ≤ 1/2+v^2 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [sq_nonneg (v^2)]
  have hK : (↑(2*m+7*H) : WithBot ℝ) ≤ P K 1 v := by
    rw [rules.attained 1 v (by norm_num) hv, WithBot.coe_le_coe, one_pow]
    linarith only [hsq, mul_le_mul_of_nonneg_left hlo hm.le]
  have hA : P A 1 v ≤ ↑(2*m+4*H) := by
    have hs := rules.split A 1 0 0 v (by norm_num) le_rfl le_rfl hv
    rw [add_zero, zero_add, rules.rank A v hv] at hs
    refine hs.trans ((add_le_add (rules.upper A 1 0 (by norm_num) le_rfl)
      (axis_le hv hr)).trans ?_)
    rw [← WithBot.coe_add, WithBot.coe_le_coe, hprod]
    norm_num
    linarith
  have hB : P (K-A) 1 v ≤ ↑(2*m+4*H) := by
    have hh : (0:ℝ) ≤ 1/2 := by norm_num
    have hs := rules.split (K-A) (1/2) 0 (1/2) v hh le_rfl hh hv
    rw [show (1:ℝ)/2+1/2 = 1 by norm_num, zero_add, rules.support _ _ hh] at hs
    refine hs.trans ((add_le_add (axis_le hh herr)
      (rules.upper _ _ _ hh hv)).trans ?_)
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    linarith only [hsq, hp, mul_le_mul_of_nonneg_left hhi hm.le]
  have hs := rules.sum A (K-A) 1 v (by norm_num) hv
  rw [add_sub_cancel] at hs
  have hc := hK.trans (hs.trans (add_le_add_left (max_le hA hB) _))
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at hc
  linarith

end
end PHCC

/-!
# Local gadget reductions

The alphabet on either side is arbitrary. A restriction selects one entry of
the row alphabet and one of the column alphabet independently. The final
theorem produces, for every admissible pad, two local maps into words of
length n. The choice of whether to reverse the weight profile is shared by
all pads, all lengths and all profiles.
-/

namespace PHCC

variable {X Y : Type*}

/-- Both parties can change the output while the other input is fixed. -/
def DependsOnBoth (g : X → Y → Bool) : Prop :=
  (∃ x x' y, g x y ≠ g x' y) ∧ (∃ x y y', g x y ≠ g x y')

def IsXorGadget (g : X → Y → Bool) : Prop :=
  ∃ (a : X → Bool) (b : Y → Bool), ∀ x y, g x y = (a x ^^ b y)

def EvenSubtables (g : X → Y → Bool) : Prop :=
  ∀ x x' y y', g x y = (g x y' ^^ (g x' y ^^ g x' y'))

theorem xor_iff_even_subtables (g : X → Y → Bool) (h : DependsOnBoth g) :
    IsXorGadget g ↔ EvenSubtables g := by
  constructor
  · rintro ⟨a, b, hab⟩ x x' y y'
    simp only [hab]
    exact (show ∀ p q r s : Bool, (p ^^ r) = ((p ^^ s) ^^ ((q ^^ r) ^^ (q ^^ s)))
      from by decide) _ _ _ _
  · intro he
    obtain ⟨x₀, _, y₀, _⟩ := h.1
    exact ⟨fun x => g x y₀, fun y => g x₀ y ^^ g x₀ y₀, fun x y => he x x₀ y y₀⟩

private theorem ontoBits {a : X → Bool} {x x' : X} (h : a x ≠ a x') :
    ∃ u : Bool → X, ∀ i, a (u i) = i := by
  refine ⟨fun i => if a x = i then x else x', ?_⟩
  intro i
  dsimp only
  split
  · assumption
  · rename_i hn
    exact (show ∀ p q r : Bool, p ≠ q → p ≠ r → q = r from by decide) _ _ _ h hn

theorem xor_restriction (g : X → Y → Bool) (h : DependsOnBoth g) (hx : IsXorGadget g) :
    ∃ (u : Bool → X) (v : Bool → Y), ∀ i j, g (u i) (v j) = (i ^^ j) := by
  obtain ⟨a, b, hab⟩ := hx
  obtain ⟨⟨x, x', y₀, hr⟩, ⟨x₀, y, y', hc⟩⟩ := h
  have ha : a x ≠ a x' := by
    intro he
    exact hr (by rw [hab, hab, he])
  have hb : b y ≠ b y' := by
    intro he
    exact hc (by rw [hab, hab, he])
  obtain ⟨u, hu⟩ := ontoBits ha
  obtain ⟨v, hv⟩ := ontoBits hb
  exact ⟨u, v, fun i j => by rw [hab, hu, hv]⟩

/-- Entries in row-major order. -/
private def gadgetTable (a b c d i j : Bool) : Bool :=
  if i then (if j then d else c) else (if j then b else a)

/-- In an odd 2-by-2 table, row and column swaps move the unique
minority bit to (true,true). -/
private theorem oddTable : ∀ a b c d : Bool, a ≠ (b ^^ (c ^^ d)) →
    ∃ r s e : Bool, ∀ i j : Bool,
      (gadgetTable a b c d (i ^^ r) (j ^^ s) ^^ e) = (i && j) := by
  decide

theorem and_restriction (g : X → Y → Bool) (h : DependsOnBoth g) (hx : ¬IsXorGadget g) :
    ∃ (e : Bool) (u : Bool → X) (v : Bool → Y),
      ∀ i j, (g (u i) (v j) ^^ e) = (i && j) := by
  have hn : ¬EvenSubtables g := fun he => hx ((xor_iff_even_subtables g h).mpr he)
  unfold EvenSubtables at hn
  simp only [not_forall] at hn
  obtain ⟨x, x', y, y', ho⟩ := hn
  obtain ⟨r, s, e, he⟩ := oddTable _ _ _ _ ho
  have ht (i j : Bool) :
      g (if i then x' else x) (if j then y' else y) =
        gadgetTable (g x y) (g x y') (g x' y) (g x' y') i j := by
    cases i <;> cases j <;> rfl
  exact ⟨e, fun i => if i ^^ r then x' else x, fun j => if j ^^ s then y' else y,
    fun i j => by rw [ht]; exact he i j⟩

theorem gadget_dichotomy (g : X → Y → Bool) (h : DependsOnBoth g) :
    (IsXorGadget g ∧ ∃ (u : Bool → X) (v : Bool → Y), ∀ i j, g (u i) (v j) = (i ^^ j)) ∨
    (¬IsXorGadget g ∧ ∃ (e : Bool) (u : Bool → X) (v : Bool → Y),
      ∀ i j, (g (u i) (v j) ^^ e) = (i && j)) := by
  by_cases hx : IsXorGadget g
  · exact Or.inl ⟨hx, xor_restriction g h hx⟩
  · exact Or.inr ⟨hx, and_restriction g h hx⟩


/-- The distances between 000, 110 and 100, 001 are 1,1,1,3. -/
theorem xor_triple (x y : Bool) :
    (x ^^ !y).toNat + ((x ^^ false).toNat + (false ^^ y).toNat) =
      1 + 2 * (x && y).toNat := by
  cases x <;> cases y <;> rfl

def bitOverlap {m : ℕ} (x y : Fin m → Bool) : ℕ :=
  ∑ i, (x i && y i).toNat

def gadgetWeight {ι : Type} [Fintype ι] (g : X → Y → Bool) (x : ι → X) (y : ι → Y) : ℕ :=
  ∑ i, (g (x i) (y i)).toNat

theorem xor_triples_weight {m : ℕ} (x y : Fin m → Bool) :
    gadgetWeight Bool.xor (Sum.elim x (Sum.elim x (fun _ : Fin m => false)))
      (Sum.elim (fun i => !y i) (Sum.elim (fun _ => false) y)) =
      m + 2 * bitOverlap x y := by
  have he := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun i _ => xor_triple (x i) (y i))
  simpa [gadgetWeight, Fintype.sum_sum_type, Finset.sum_add_distrib,
    bitOverlap, Finset.mul_sum] using he

private theorem padWords {ι : Type} [Fintype ι] {n k : ℕ}
    (g : X → Y → Bool) (x₀ x₁ : X) (y₀ y₁ : Y)
    (h₀ : g x₀ y₀ = false) (h₁ : g x₁ y₁ = true) (h : Fintype.card ι + k ≤ n) :
    ∃ (A : (ι → X) → Fin n → X) (B : (ι → Y) → Fin n → Y),
      ∀ x y, gadgetWeight g (A x) (B y) = gadgetWeight g x y + k := by
  let z := n - (Fintype.card ι + k)
  let e : (ι ⊕ (Fin k ⊕ Fin z)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; unfold z; omega)
  refine ⟨fun x i => Sum.elim x (Sum.elim (fun _ => x₁) (fun _ => x₀)) (e.symm i),
          fun y i => Sum.elim y (Sum.elim (fun _ => y₁) (fun _ => y₀)) (e.symm i), ?_⟩
  intro x y
  unfold gadgetWeight
  rw [← e.sum_comp]
  simp [Fintype.sum_sum_type, h₀, h₁]

/-- One choice of stride and global output flip works for all admissible pads. -/
theorem gadget_padded_reduction (g : X → Y → Bool) (h : DependsOnBoth g) :
    ∃ (s : ℕ) (e : Bool), (s = 1 ∨ s = 2) ∧ (s = 2 ↔ IsXorGadget g) ∧
    ∀ m n j : ℕ, m ≤ j → j + 2*m ≤ n →
      ∃ (A : (Fin m → Bool) → Fin n → X) (B : (Fin m → Bool) → Fin n → Y),
        ∀ x y, gadgetWeight (fun u v => g u v ^^ e) (A x) (B y) =
          j + s * bitOverlap x y := by
  rcases gadget_dichotomy g h with ⟨hx,u,v,hu⟩ | ⟨hx,e,u,v,hu⟩
  · refine ⟨2, false, Or.inr rfl, iff_of_true rfl hx, ?_⟩
    intro m n j lo hi
    obtain ⟨A,B,hab⟩ := padWords (ι := Fin m ⊕ (Fin m ⊕ Fin m)) (n := n) (k := j-m)
      g (u false) (u true) (v false) (v false) (hu false false) (hu true false)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    refine ⟨fun x => A (u ∘ (Sum.elim x (Sum.elim x (fun _ => false)))),
            fun y => B (v ∘ (Sum.elim (fun i => !y i) (Sum.elim (fun _ => false) y))), ?_⟩
    intro x y
    simp only [Bool.xor_false, hab]
    have he := xor_triples_weight x y
    simp only [gadgetWeight, Function.comp_apply, hu] at he ⊢
    rw [he]
    omega
  · refine ⟨1, e, Or.inl rfl, iff_of_false (by decide) hx, ?_⟩
    intro m n j _ hi
    obtain ⟨A,B,hab⟩ := padWords (ι := Fin m) (n := n) (k := j)
      (fun a b => g a b ^^ e) (u false) (u true) (v false) (v true) (hu false false) (hu true true)
      (by rw [Fintype.card_fin]; omega)
    exact ⟨fun x => A (u ∘ x), fun y => B (v ∘ y), fun x y => by
      rw [hab]; simp [gadgetWeight, bitOverlap, hu, Nat.add_comm]⟩

end PHCC

namespace PHCC

open Polynomial

/-- If an injective shift has no eigenvalue outside {0,1}, then the characteristic
polynomial divides X^(p^a) - 1 as soon as p^a reaches the dimension. -/
theorem eigen_or_period {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (p a : ℕ) [Fact p.Prime] [CharP K p]
    (T : Module.End K V) (hinj : Function.Injective T)
    (hdim : Module.finrank K V ≤ p ^ a) :
    (∃ c : K, c ≠ 0 ∧ c ≠ 1 ∧ ∃ v : V, v ≠ 0 ∧ T v = c • v) ∨ T ^ (p ^ a) = 1 := by
  apply or_iff_not_imp_left.mpr
  intro h
  have hroot : ∀ c ∈ T.charpoly.roots, c = (1 : K) := by
    intro c hc
    have hev := (T.hasEigenvalue_iff_isRoot_charpoly c).mpr
      ((mem_roots T.charpoly_monic.ne_zero).mp hc)
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hne : c ≠ 0 := by
      intro hc0
      apply hv.2
      apply hinj
      rw [hv.apply_eq_smul, hc0, zero_smul, map_zero]
    by_contra hc1
    exact h ⟨c, hne, hc1, v, hv.2, hv.apply_eq_smul⟩
  have hp : T.charpoly = (X - 1) ^ Module.finrank K V := by
    have hsplit := IsAlgClosed.splits T.charpoly
    have hm : T.charpoly.roots.map (fun c => X - C c) =
        T.charpoly.roots.map (Function.const K (X - 1)) := by
      apply Multiset.map_congr rfl
      intro c hc
      simp [hroot c hc]
    calc
      _ = _ := hsplit.eq_prod_roots_of_monic T.charpoly_monic
      _ = _ := by rw [hm, Multiset.map_const, Multiset.prod_replicate,
        ← hsplit.natDegree_eq_card_roots, T.charpoly_natDegree]
  have hnil : (T - 1) ^ Module.finrank K V = 0 := by
    have hch := T.aeval_self_charpoly
    rw [hp, map_pow, map_sub, aeval_X, map_one] at hch
    exact hch
  have hpow := pow_eq_zero_of_le hdim hnil
  have hfr := congrArg (aeval T) (sub_pow_char_pow (p := p) (X : K[X]) 1 a)
  rw [one_pow, map_pow, map_sub, aeval_X, map_one, map_sub, map_pow, aeval_X, map_one] at hfr
  exact sub_eq_zero.mp (hfr.symm.trans hpow)

end PHCC

namespace PHCC

/-- A sequence in the span of length-L windows is a linear combination
of at most L original windows, even if the set of windows is infinite. -/
theorem compression {K : Type*} [Field K] {L : ℕ} (U : Set (Fin L → K))
    (x : Fin L → K) (hx : x ∈ Submodule.span K U) :
    ∃ (r : ℕ) (v : Fin r → Fin L → K) (c : Fin r → K),
      r ≤ L ∧ (∀ i, v i ∈ U) ∧ ∑ i, c i • v i = x := by
  classical
  obtain ⟨B, hBU, hspan, hli⟩ := exists_linearIndependent K U
  let _ : Fintype B := hli.setFinite.fintype
  let e := (Fintype.equivFin B).symm
  let v : Fin (Fintype.card B) → Fin L → K := fun i => (e i).val
  have hr : Set.range v = B := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hy
      obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hx' : x ∈ Submodule.span K (Set.range v) := by
    rwa [hr, hspan]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx'
  refine ⟨Fintype.card B, v, c, ?_, fun i => hBU (e i).property, hc⟩
  simpa using hli.fintype_card_le_finrank

end PHCC

/-!
The finite-window argument. F may be an arbitrary field-valued sequence.
The endpoints lo, hi are endpoints of the interval of starts, both included.
-/
noncomputable section
open Module Submodule Set
namespace PHCC
variable {K : Type*} [Field K] {k : ℕ}

def step (x y : Fin (k+1) → K) : Prop :=
  ∀ i : Fin k, y i.castSucc = x i.succ

def win (F : ℕ → K) (k d j : ℕ) : Fin (k+1) → K := fun i => F (j + d * i.val)

def rows (F : ℕ → K) (k d lo hi : ℕ) : Set (Fin (k+1) → K) :=
  {v | ∃ j, lo ≤ j ∧ j ≤ hi ∧ v = win F k d j}

def geom (k : ℕ) (c : K) : Fin (k+1) → K := fun i => c ^ i.val

omit [Field K] in
theorem win_step (F : ℕ → K) (k d j : ℕ) :
    step (win F k d j) (win F k d (j+d)) := by
  intro i
  simp only [win, Fin.val_castSucc, Fin.val_succ, Nat.mul_succ]
  congr 1
  omega

theorem lift_step {U : Set (Fin (k+1) → K)} {V : Submodule K (Fin (k+1) → K)}
    (b : Bool)
    (h : ∀ x ∈ U, ∃ y ∈ V, if b then step x y else step y x) :
    ∀ x ∈ span K U, ∃ y ∈ V, if b then step x y else step y x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ hx => exact h _ hx
  | zero => exact ⟨0, V.zero_mem, by cases b <;> simp [step]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,eu⟩ := hx
    obtain ⟨v,hv,ev⟩ := hy
    refine ⟨u+v,V.add_mem hu hv,?_⟩
    cases b <;> simp [step] at eu ev ⊢ <;> intro i <;> rw [eu i,ev i]
  | smul a x _ hx =>
    obtain ⟨u,hu,eu⟩ := hx
    refine ⟨a • u,V.smul_mem a hu,?_⟩
    cases b <;> simp [step] at eu ⊢ <;> intro i <;> simp [eu i]

/-- If a vector is free in the last coordinate, one can prescribe successively
longer suffixes. This proves uniqueness in any proper subspace. -/
theorem all_of_free (V : Submodule K (Fin (k+1) → K))
    (hf : ∀ x ∈ V, ∃ y ∈ V, step x y)
    (e : Fin (k+1) → K) (he : e ∈ V)
    (hzero : ∀ i : Fin k, e i.castSucc = 0) (hne : e (Fin.last k) ≠ 0) :
    ∀ z, z ∈ V := by
  have aux : ∀ m : ℕ, ∀ z : Fin (k+1) → K, ∃ x ∈ V,
      ∀ i : Fin (k+1), k < i.val + m → x i = z i := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0,V.zero_mem,by intros; omega⟩
    | succ m ih =>
      intro z
      obtain ⟨x,hx,h⟩ := ih (fun i => z ⟨i.val-1,by omega⟩)
      obtain ⟨y,hy,hs⟩ := hf x hx
      let a := (z (Fin.last k) - y (Fin.last k)) / e (Fin.last k)
      refine ⟨y+a • e,V.add_mem hy (V.smul_mem a he),?_⟩
      intro i hi
      by_cases hi' : i.val = k
      · have h' : i = Fin.last k := Fin.ext hi'
        rw [h',Pi.add_apply, Pi.smul_apply,smul_eq_mul]
        dsimp [a]
        rw [div_mul_cancel₀ _ hne, add_sub_cancel]
      · let j : Fin k := ⟨i.val,by omega⟩
        have heq : i = j.castSucc := rfl
        rw [heq, Pi.add_apply, Pi.smul_apply, hzero j, smul_zero, add_zero, hs j]
        exact h j.succ (by simp [j]; omega)
  intro z
  obtain ⟨x,hx,h⟩ := aux (k+1) z
  rwa [← show x = z from funext fun i => h i (by omega)]

theorem shiftEnd (V : Submodule K (Fin (k+1) → K))
    (hf : ∀ x ∈ V, ∃ y ∈ V, step x y)
    (hb : ∀ y ∈ V, ∃ x ∈ V, step x y)
    (hp : ¬ ∀ x, x ∈ V) :
    ∃ T : Module.End K V, Function.Injective T ∧
      ∀ x y : V, step x.val y.val ↔ T x = y := by
  have unique : ∀ (x y z : V), step x.val y.val → step x.val z.val → y = z := by
    intro x y z hy hz
    have hz' : ∀ i : Fin k, (y.val - z.val) i.castSucc = 0 := by
      intro i; rw [Pi.sub_apply, hy i, hz i, sub_self]
    have he : (y.val - z.val) (Fin.last k) = 0 := by
      by_contra h
      exact hp (all_of_free V hf _ (V.sub_mem y.property z.property) hz' h)
    apply Subtype.ext
    funext i
    by_cases hi : i.val = k
    · have heq : i = Fin.last k := Fin.ext hi
      rw [heq]; exact sub_eq_zero.mp he
    · exact sub_eq_zero.mp (hz' ⟨i.val, by omega⟩)
  let f : V → V := fun x =>
    ⟨(hf _ x.property).choose, (hf _ x.property).choose_spec.1⟩
  have h : ∀ x : V, step x.val (f x).val := fun x => (hf _ x.property).choose_spec.2
  let T : Module.End K V :=
    { toFun := f
      map_add' := by
        intro x y
        apply unique _ _ _ (h (x+y))
        intro i
        change (f x).val i.castSucc + (f y).val i.castSucc = x.val i.succ + y.val i.succ
        rw [h x i,h y i]
      map_smul' := by
        intro a x
        apply unique _ _ _ (h (a • x))
        intro i
        change a • (f x).val i.castSucc = a • x.val i.succ
        rw [h x i] }
  refine ⟨T, LinearMap.injective_iff_surjective.mpr ?_, ?_⟩
  · intro y
    obtain ⟨x,hx,he⟩ := hb _ y.property
    exact ⟨⟨x,hx⟩,unique ⟨x,hx⟩ _ _ (h _) he⟩
  · intro x y
    exact ⟨fun e => unique _ _ _ (h x) e,fun e => e ▸ (show step x.val (T x).val from h x)⟩

/-- A space with both predecessor and successor extensions contains a nontrivial
geometric progression, or its shift has order dividing the chosen prime power. -/
theorem stable_space (V : Submodule K (Fin (k+1) → K))
    (hf : ∀ x ∈ V, ∃ y ∈ V, step x y)
    (hb : ∀ y ∈ V, ∃ x ∈ V, step x y)
    (p a : ℕ) [Fact p.Prime] [CharP K p] [IsAlgClosed K] (hdim : k+1 ≤ p^a) :
    (∃ c : K, c ≠ 0 ∧ c ≠ 1 ∧ geom k c ∈ V) ∨
      ∃ T : Module.End K V, T ^ (p ^ a) = 1 ∧ ∀ x y : V, step x.val y.val ↔ T x = y := by
  classical
  by_cases hall : ∀ x, x ∈ V
  · obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
    simp at hc
    exact Or.inl ⟨c,hc.1,hc.2,hall _⟩
  obtain ⟨T,hinj,hs⟩ := shiftEnd V hf hb hall
  have hrank : Module.finrank K V ≤ p ^ a := by
    apply V.finrank_le.trans
    simpa [Module.finrank_pi] using hdim
  rcases eigen_or_period p a T hinj hrank with ⟨c,hc,hc1,v,hv,hev⟩ | hper
  · left
    refine ⟨c,hc,hc1,?_⟩
    have hr := (hs v (c • v)).mpr hev
    have he : ∀ i : Fin (k+1), v.val i = v.val 0 * c ^ i.val := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have hh : c * v.val i.castSucc = v.val i.succ := hr i
        rw [← hh, ih, Fin.val_succ, Fin.val_castSucc, pow_succ]
        ring
    have h0 : v.val 0 ≠ 0 := by
      intro hz
      apply hv
      apply Subtype.ext
      funext i
      rw [he i, hz, zero_mul]
      rfl
    have hg : geom k c = (v.val 0)⁻¹ • v.val := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, he i, inv_mul_cancel_left₀ h0]
      rfl
    rw [hg]
    exact V.smul_mem _ v.property
  · exact Or.inr ⟨T,hper,hs⟩

end PHCC
end

noncomputable section
open Module Submodule Set
namespace PHCC
variable {K : Type*} [Field K]

/-- A descending sequence of subspaces of a length-L word space
has a stationary step among the first L+1 steps. -/
theorem stationary {L : ℕ} (V : ℕ → Submodule K (Fin L → K))
    (h : ∀ i, V (i+1) ≤ V i) : ∃ i ≤ L, V (i+1) = V i := by
  by_contra! hn
  have aux : ∀ i, i ≤ L+1 → finrank K (V i) + i ≤ L := by
    intro i
    induction i with
    | zero => intro; simpa using (V 0).finrank_le
    | succ i ih =>
      intro hi
      have hlt : finrank K (V (i+1)) < finrank K (V i) := by
        by_contra! hh
        exact hn i (by omega) (Submodule.eq_of_le_of_finrank_le (h i) hh)
      have := ih (by omega)
      omega
  have := aux (L+1) le_rfl
  omega

/-- The shift lemma. Window length L = k+1. One may choose ANY p^a ≥ L.
The initial interval of starts is [lo,hi]. The period holds after deleting
d*L starts on each side. -/
theorem window_alternative [IsAlgClosed K] (F : ℕ → K) (k d lo hi p a : ℕ)
    [Fact p.Prime] [CharP K p] (hdim : k+1 ≤ p^a) :
    (∃ (c : K) (r : ℕ) (j : Fin r → ℕ) (b : Fin r → K),
      c ≠ 0 ∧ c ≠ 1 ∧ r ≤ k+1 ∧ (∀ i, lo ≤ j i ∧ j i ≤ hi) ∧
      ∀ t : Fin (k+1), ∑ i, b i * F (j i + d*t.val) = c^t.val) ∨
    (∀ j, lo + d*(k+1) ≤ j → j + d*p^a + d*(k+1) ≤ hi → F j = F (j+d*p^a)) := by
  classical
  let U := fun h : ℕ => {v | ∃ j, lo + d*h ≤ j ∧ j + d*h ≤ hi ∧ v = win F k d j}
  let V := fun h => span K (U h)
  have dec : ∀ h, V (h+1) ≤ V h := by
    intro h
    apply span_mono
    rintro _ ⟨j,hj,hj',rfl⟩
    rw [Nat.mul_succ] at hj hj'
    exact ⟨j,by omega,by omega,rfl⟩
  obtain ⟨h,hh,he⟩ := stationary V dec
  have mem : ∀ i, lo+d*h ≤ i → i+d*h ≤ hi → win F k d i ∈ V h :=
    fun i hl hr => subset_span (show win F k d i ∈ U h from ⟨i,hl,hr,rfl⟩)
  have succs : ∀ x ∈ V h, ∃ y ∈ V h, step x y := by
    intro x hx
    rw [← he] at hx
    refine lift_step (U := U (h+1)) (V := V h) true ?_ x hx
    rintro _ ⟨j,hl,hr,rfl⟩
    rw [Nat.mul_succ] at hl hr
    exact ⟨_,mem (j+d) (by omega) (by omega),win_step F k d j⟩
  have preds : ∀ y ∈ V h, ∃ x ∈ V h, step x y := by
    intro x hx
    rw [← he] at hx
    refine lift_step (U := U (h+1)) (V := V h) false ?_ x hx
    rintro _ ⟨j,hl,hr,rfl⟩
    rw [Nat.mul_succ] at hl hr
    refine ⟨_,mem (j-d) (by omega) (by omega),?_⟩
    have ht := win_step F k d (j-d)
    rwa [Nat.sub_add_cancel (show d ≤ j by omega)] at ht
  rcases stable_space (V h) succs preds p a hdim with ⟨c,h0,h1,hc⟩ | ⟨T,hT,ht⟩
  · left
    obtain ⟨r,v,b,hr,hv,hb⟩ := compression (U h) _ hc
    change ∀ i, ∃ j, lo+d*h ≤ j ∧ j+d*h ≤ hi ∧ v i = win F k d j at hv
    choose j hj using hv
    refine ⟨c,r,j,b,h0,h1,hr,?_,?_⟩
    · intro i
      obtain ⟨h₁,h₂,_⟩ := hj i
      omega
    · intro t
      have hval := congrFun hb t
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,geom] at hval
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hval
      rw [(hj i).2.2]; rfl
  · right
    intro j hl hr
    have hle := Nat.mul_le_mul_left d hh
    let x : V h := ⟨_,mem j (by omega) (by omega)⟩
    have iter : ∀ n, n ≤ p^a → ((T^n) x).val = win F k d (j+d*n) := by
      intro n
      induction n with
      | zero => intro; simp [x]
      | succ n ih =>
        intro hn
        have hdn := Nat.mul_le_mul_left d hn
        let y : V h := ⟨_,mem (j+d*(n+1)) (by omega) (by omega)⟩
        rw [pow_succ',mul_apply_eq_comp]
        apply congrArg Subtype.val (show T ((T^n) x) = y from ?_)
        apply (ht _ _).mp
        rw [ih (by omega)]
        change step _ (win F k d (j+d*(n+1)))
        rw [Nat.mul_succ,← Nat.add_assoc]
        exact win_step _ _ _ _
    have hw := iter (p^a) le_rfl
    rw [hT,one_apply_eq_self] at hw
    simpa [win,x] using congrFun hw 0
end PHCC
end

/-!
Finite periods for the classification argument in Section 4.

All intervals are inclusive. We use subtraction in Euclid's algorithm.
At each step the same trimmed interval works for the smaller pair.
-/

namespace PHCC

/-- The gap between two periods is a period. Near the right endpoint,
take the shorter step backwards first, so both steps stay in the interval. -/
private theorem period_sub {α : Type*} (F : ℕ → α) (lo hi A B : ℕ)
    (hBA : B ≤ A) (hlen : lo + (A + B) ≤ hi + 1)
    (pA : ∀ j, lo ≤ j → j + A ≤ hi → F j = F (j + A))
    (pB : ∀ j, lo ≤ j → j + B ≤ hi → F j = F (j + B)) :
    ∀ j, lo ≤ j → j + (A - B) ≤ hi → F j = F (j + (A - B)) := by
  intro j hj hj'
  by_cases h : j + A ≤ hi
  · calc
      F j = F (j + A) := pA j hj h
      _ = F (j + (A - B) + B) := by rw [show j + (A - B) + B = j + A by omega]
      _ = F (j + (A - B)) := (pB _ (by omega) (by omega)).symm
  · have hleft : lo ≤ j - B := by omega
    calc
      F j = F (j - B + B) := by rw [show j - B + B = j by omega]
      _ = F (j - B) := (pB _ hleft (by omega)).symm
      _ = F (j - B + A) := pA _ hleft (by omega)
      _ = F (j + (A - B)) := by rw [show j - B + A = j + (A - B) by omega]

/-- Two periods with coprime multipliers force their common scale as a period
when the interval contains at least the sum of the periods many positions. -/
theorem coprime_periods_of_length {α : Type*} (F : ℕ → α) (lo hi s a b : ℕ)
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hlen : lo + s * (a + b) ≤ hi + 1)
    (pa : ∀ j, lo ≤ j → j + s * a ≤ hi → F j = F (j + s * a))
    (pb : ∀ j, lo ≤ j → j + s * b ≤ hi → F j = F (j + s * b)) :
    ∀ j, lo ≤ j → j + s ≤ hi → F j = F (j + s) := by
  rw [Nat.mul_add] at hlen
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have pd := period_sub F lo hi (s * b) (s * a)
      (Nat.mul_le_mul_left s (Nat.le_of_lt hab)) (by omega) pb pa
    rw [← Nat.mul_sub] at pd
    exact coprime_periods_of_length F lo hi s a (b - a) hs ha (by omega)
      ((Nat.coprime_sub_self_right (Nat.le_of_lt hab)).mpr hc)
      (by rw [show a + (b - a) = b by omega]; omega) pa pd
  · subst b
    have h1 := (Nat.coprime_self a).mp hc
    simpa only [h1, Nat.mul_one] using pa
  · have pd := period_sub F lo hi (s * a) (s * b)
      (Nat.mul_le_mul_left s (Nat.le_of_lt hab)) hlen pa pb
    rw [← Nat.mul_sub] at pd
    exact coprime_periods_of_length F lo hi s (a - b) b hs (by omega) hb
      ((Nat.coprime_sub_self_left (Nat.le_of_lt hab)).mpr hc)
      (by rw [Nat.sub_add_cancel (Nat.le_of_lt hab)]; omega) pd pb
termination_by a + b
decreasing_by all_goals omega

/-- Scaled periods on an arbitrarily trimmed interval. -/
theorem coprime_periods {α : Type*} (F : ℕ → α) (lo hi s a b : ℕ)
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hlen : lo + s * (a + b) ≤ hi)
    (pa : ∀ j, lo ≤ j → j + s * a ≤ hi → F j = F (j + s * a))
    (pb : ∀ j, lo ≤ j → j + s * b ≤ hi → F j = F (j + s * b)) :
    ∀ j, lo ≤ j → j + s ≤ hi → F j = F (j + s) :=
  coprime_periods_of_length F lo hi s a b hs ha hb hc (by omega) pa pb

/-- A word of length at least a + b with coprime periods a, b is constant. -/
theorem constant_of_coprime_periods {α : Type*} (F : ℕ → α) (lo hi a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hlen : lo + (a + b) ≤ hi + 1)
    (pa : ∀ j, lo ≤ j → j + a ≤ hi → F j = F (j + a))
    (pb : ∀ j, lo ≤ j → j + b ≤ hi → F j = F (j + b)) :
    ∀ j, lo ≤ j → j ≤ hi → F j = F lo := by
  have p := coprime_periods_of_length F lo hi 1 a b (by decide) ha hb hc
    (by simpa only [Nat.one_mul] using hlen)
    (by simpa only [Nat.one_mul] using pa)
    (by simpa only [Nat.one_mul] using pb)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; rfl
  | succ j hj ih =>
    intro h
    exact (p j hj h).symm.trans (ih (by omega))

end PHCC

/-!
# Symmetric sensitivity

A Boolean string is its support in `Fin n`. We count the changed inputs
for every fixed set of one or two flipped coordinates, then average over
the flip set. The profile is used only at weights between zero and n.
-/

namespace PHCC
namespace Influence

open Finset

variable {n s : ℕ}

/-- Flipping the coordinates of T replaces the input support by its
symmetric difference with T. -/
def flip (X T : Finset (Fin n)) := (X \ T) ∪ (T \ X)

/-- Number of inputs on which flipping T changes the function. -/
def changes (F : ℕ → Bool) (T : Finset (Fin n)) : ℕ :=
  #((univ : Finset (Fin n)).powerset.filter fun X => F #X ≠ F #(flip X T))

def jumps (F : ℕ → Bool) (n s : ℕ) :=
  (range (n - s + 1)).filter fun j => F j ≠ F (j + s)

def layerSum (F : ℕ → Bool) (n s : ℕ) :=
  ∑ j ∈ jumps F n s, (n - s).choose j

private theorem byWeight {α : Type*} (A : Finset α) (g : ℕ → ℕ) :
    (∑ B ∈ A.powerset, g #B) = ∑ j ∈ range (#A + 1), (#A).choose j * g j := by
  rw [sum_powerset]
  refine sum_congr rfl fun j _ => ?_
  simpa using sum_powersetCard j A g

private theorem splitCount (F : ℕ → Bool) (T : Finset (Fin n)) :
    changes F T = ∑ A ∈ (univ \ T).powerset, ∑ B ∈ T.powerset,
      if F (#A + #B) ≠ F (#A + (#T - #B)) then 1 else 0 := by
  rw [changes, card_filter, ← sum_product']
  refine sum_bij' (fun X _ => (X \ T, X ∩ T)) (fun P _ => P.1 ∪ P.2) ?_ ?_ ?_ ?_ ?_
  · intro X _
    simp only [mem_product, mem_powerset]
    exact ⟨sdiff_subset_sdiff (subset_univ X) (Subset.rfl), inter_subset_right⟩
  · intro P _
    exact mem_powerset.mpr (subset_univ _)
  · intro X _
    ext i
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · rintro ⟨A, B⟩ h
    simp only [mem_product, mem_powerset] at h
    obtain ⟨ha, hb⟩ := h
    have hA : ∀ i ∈ A, i ∉ T := fun _ hi => (mem_sdiff.mp (ha hi)).2
    apply Prod.ext <;> ext i <;> simp only [mem_union, mem_sdiff, mem_inter] <;> grind
  · intro X _
    have h1 : #(X \ T) + #(X ∩ T) = #X := by
      have d : Disjoint (X \ T) (X ∩ T) := by
        exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
      rw [← card_union_of_disjoint d]
      congr 1
      ext i
      simp only [mem_union, mem_sdiff, mem_inter]
      tauto
    have h2 : #(flip X T) = #(X \ T) + (#T - #(X ∩ T)) := by
      have d : Disjoint (X \ T) (T \ X) := by
        exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
      have heq : T \ X = T \ (X ∩ T) := by
        ext i
        simp only [mem_sdiff, mem_inter]
        tauto
      rw [flip, card_union_of_disjoint d, heq, card_sdiff_of_subset inter_subset_right]
    simp only [h1, h2]

private theorem innerCount (F : ℕ → Bool) (T : Finset (Fin n))
    (hs : #T = 1 ∨ #T = 2) (a : ℕ) :
    (∑ B ∈ T.powerset, if F (a + #B) ≠ F (a + (#T - #B)) then 1 else 0) =
      if F a ≠ F (a + #T) then 2 else 0 := by
  rw [byWeight T (fun j => if F (a + j) ≠ F (a + (#T - j)) then 1 else 0)]
  rcases hs with h | h <;> rw [h] <;>
    simp [sum_range_succ, Nat.choose] <;> grind

/-- The exact number of changed inputs for each choice of flip set. -/
theorem changes_eq (F : ℕ → Bool) (T : Finset (Fin n))
    (hs : #T = 1 ∨ #T = 2) :
    changes F T = 2 * layerSum F n #T := by
  rw [splitCount]
  simp_rw [innerCount F T hs]
  rw [byWeight (univ \ T) (fun j => if F j ≠ F (j + #T) then 2 else 0)]
  rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin,
    layerSum, jumps, sum_filter, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp [Nat.mul_comm]

/-- Number of pairs of a flip set of size s and an input whose value changes. -/
def jointCount (F : ℕ → Bool) (n s : ℕ) :=
  ∑ T ∈ (univ : Finset (Fin n)).powersetCard s, changes F T

/-- Formula (3) with denominators cleared. There are 2^n inputs and
n.choose s equally likely flip sets. -/
theorem sensitivity_count (F : ℕ → Bool) (hs : s = 1 ∨ s = 2) :
    n * jointCount F n s = n.choose s * (2 * n * layerSum F n s) := by
  unfold jointCount
  have h : ∀ T ∈ (univ : Finset (Fin n)).powersetCard s, changes F T = 2 * layerSum F n s := by
    intro T hT
    have hcard := (mem_powersetCard.mp hT).2
    rw [changes_eq F T (by rwa [hcard]), hcard]
  rw [sum_const_nat h, card_powersetCard, card_univ, Fintype.card_fin]
  ac_rfl


/-- n times the change probability under independent uniform input and flip set. -/
def sensitivity (F : ℕ → Bool) (n s : ℕ) : ℚ :=
  ↑(n * jointCount F n s) / ((2 : ℚ)^n * ↑(n.choose s))

theorem sensitivity_eq (F : ℕ → Bool) (hs : s = 1 ∨ s = 2) (hn : s ≤ n) :
    (2 : ℚ)^n * sensitivity F n s = 2 * n * layerSum F n s := by
  have hc : (↑(n.choose s) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hp : (2 : ℚ)^n ≠ 0 := pow_ne_zero _ (by decide)
  rw [sensitivity, sensitivity_count F hs, ← mul_div_assoc, div_eq_iff (mul_ne_zero hp hc)]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, mul_comm ((2 : ℚ)^n * ↑(n.choose s))]

end Influence
end PHCC

end PartPHCC


/-! ## Model -/
section PartModel

namespace PHCC
/-- All leaves are arbitrary rectangles. p = 0 disables modular gates.
Width is a fan-in bound, depth is an upper bound. At fixed depth, this
is polynomially equivalent to bounding the total number of gates. -/
inductive RC {X Y : Type} (p W : ℕ) : ℕ → (X → Y → Bool) → Prop
  | rect (d : ℕ) (u : X → Bool) (v : Y → Bool) : RC p W d (fun x y => u x && v y)
  | neg {d : ℕ} {f : X → Y → Bool} : RC p W d f → RC p W (d+1) (fun x y => !(f x y))
  | conj {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W)
      (f : ι → X → Y → Bool) (hs : ∀ i, RC p W d (f i)) :
      RC p W (d+1) (fun x y => decide (∀ i, f i x y = true))
  | modp {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W) (hp : p ≠ 0)
      (f : ι → X → Y → Bool) (hs : ∀ i, RC p W d (f i)) :
      RC p W (d+1) (fun x y => decide ((∑ i, (f i x y).toNat) % p = 0))
  | pad {d : ℕ} {f : X → Y → Bool} : RC p W d f → RC p W (d+1) f

def Lift {X Y : Type} (g : X → Y → Bool) (F : ℕ → Bool) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) : Bool := F (gadgetWeight g x y)

def Central (F : ℕ → Bool) (n u q : ℕ) : Prop :=
  ∀ j, u ≤ j → j + q + u ≤ n → F j = F (j+q)
end PHCC

end PartModel


/-! ## RankTools -/
section PartRankTools

/-! Rank inequalities for entrywise operations on communication matrices. -/

namespace PHCC

variable {X Y K ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [Field K]

omit [Fintype Y] in
/-- Expand each column in a basis of the column space. -/
theorem rk_decompose (A : Matrix X Y K) :
    ∃ (u : Fin A.rank → X → K) (v : Fin A.rank → Y → K),
      ∀ x y, A x y = ∑ i, u i x * v i y := by
  let V := Submodule.span K (Set.range A.col)
  let b := Module.finBasisOfFinrankEq K V A.finrank_span_range_col
  let a : Y → V := fun y => ⟨A.col y, Submodule.subset_span (Set.mem_range_self y)⟩
  refine ⟨fun i => (b i).val, fun i y => b.repr (a y) i, ?_⟩
  intro x y
  let ev := (LinearMap.proj x : (X → K) →ₗ[K] K).comp V.subtype
  have he := congrArg (fun z : V => ev z) (b.sum_repr (a y))
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm] at he
  exact he.symm

omit [Fintype X] in
theorem rk_bound (A : Matrix X Y K) (u : ι → X → K) (v : ι → Y → K)
    (h : ∀ x y, A x y = ∑ i, u i x * v i y) :
    A.rank ≤ Fintype.card ι := by
  let B : Matrix X ι K := Matrix.of fun x i => u i x
  let C : Matrix ι Y K := Matrix.of v
  have hA : A = B * C := by ext x y; exact h x y
  rw [hA]
  exact (Matrix.rank_mul_le_left B C).trans B.rank_le_card_width

theorem rk_add (A B : Matrix X Y K) : (A + B).rank ≤ A.rank + B.rank := by
  obtain ⟨u, v, ha⟩ := rk_decompose A
  obtain ⟨s, t, hb⟩ := rk_decompose B
  have h := rk_bound (A+B) (Sum.elim u s) (Sum.elim v t) (by
    intro x y
    simp only [Matrix.add_apply, ha, hb, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr])
  simpa only [Fintype.card_sum, Fintype.card_fin] using h

omit [Fintype X] in
theorem rk_smul (c : K) (A : Matrix X Y K) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)).le

theorem rk_sub (A B : Matrix X Y K) : (A - B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg]
  have hB : (-B).rank ≤ B.rank := by simpa using rk_smul (-1 : K) B
  exact (rk_add A (-B)).trans (Nat.add_le_add_left hB _)

theorem rk_pointwise_mul (A B : Matrix X Y K) :
    Matrix.rank (Matrix.of fun x y => A x y * B x y) ≤ A.rank * B.rank := by
  obtain ⟨u, v, ha⟩ := rk_decompose A
  obtain ⟨s, t, hb⟩ := rk_decompose B
  have h := rk_bound (ι := Fin A.rank × Fin B.rank)
    (Matrix.of fun x y => A x y * B x y)
    (fun i x => u i.1 x * s i.2 x) (fun i y => v i.1 y * t i.2 y) (by
      intro x y
      simp only [Matrix.of_apply, ha, hb, Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring)
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

omit [Fintype X] in
theorem rk_rect (u : X → K) (v : Y → K) :
    Matrix.rank (Matrix.of fun x y => u x * v y) ≤ 1 := by
  exact Matrix.rank_vecMulVec_le u v

omit [Fintype X] in
theorem rk_ones :
    Matrix.rank (Matrix.of fun (_ : X) (_ : Y) => (1 : K)) ≤ 1 := by
  simpa using rk_rect (fun (_ : X) => (1 : K)) (fun (_ : Y) => (1 : K))

theorem rk_not (A : Matrix X Y K) :
    Matrix.rank (Matrix.of fun x y => 1 - A x y) ≤ 1 + A.rank := by
  exact (rk_sub (Matrix.of fun _ _ => 1) A).trans (Nat.add_le_add_right rk_ones A.rank)

theorem rank_sum_smul (A : ι → Matrix X Y K) (c : ι → K) (R : ℕ)
    (h : ∀ i, (A i).rank ≤ R) :
    (∑ i, c i • A i).rank ≤ Fintype.card ι * R := by
  classical
  suffices hs : ∀ s : Finset ι, (∑ i ∈ s, c i • A i).rank ≤ s.card * R by
    simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (rk_add _ _).trans (Nat.add_le_add ((rk_smul _ _).trans (h i)) ih)

theorem rk_sum (A : ι → Matrix X Y K) (t : ι → K) (r : ℕ)
    (h : ∀ i, (A i).rank ≤ r) :
    Matrix.rank (Matrix.of fun x y => ∑ i, t i * A i x y) ≤ Fintype.card ι * r := by
  have he : (Matrix.of fun x y => ∑ i, t i * A i x y) = ∑ i, t i • A i := by
    ext x y
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [he]
  exact rank_sum_smul A t r h

theorem rk_prod (A : ι → Matrix X Y K) (r : ℕ) (h : ∀ i, (A i).rank ≤ r) :
    Matrix.rank (Matrix.of fun x y => ∏ i, A i x y) ≤ r ^ Fintype.card ι := by
  classical
  suffices hs : ∀ s : Finset ι,
      Matrix.rank (Matrix.of fun x y => ∏ i ∈ s, A i x y) ≤ r ^ s.card by
    simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    exact rk_ones
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ, Nat.mul_comm _ r]
    exact (rk_pointwise_mul (A i) (Matrix.of fun x y => ∏ j ∈ s, A j x y)).trans
      (Nat.mul_le_mul (h i) ih)

theorem rk_pow (A : Matrix X Y K) (n : ℕ) :
    Matrix.rank (Matrix.of fun x y => (A x y)^n) ≤ A.rank ^ n := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    rk_prod (ι := Fin n) (fun _ => A) A.rank (fun _ => le_rfl)

end PHCC

end PartRankTools


/-! ## Hash -/
section PartHash

namespace PHCC

open Finset

variable {ι Ω K : Type*} [Fintype ι] [Fintype Ω] [Field K] [DecidableEq K]

/-- Pair a mask with the mask that flips one nonzero coordinate.
At most one member of each pair can give zero. -/
private theorem masks_half [DecidableEq ι] (x : ι → K) (hx : ¬ ∀ i, x i = 0) :
    2 * (∑ a : ι → Bool, if (∑ i, (a i).toNat * x i) = 0 then 1 else 0)
      ≤ Fintype.card (ι → Bool) := by
  obtain ⟨i,hi⟩ := not_forall.mp hx
  let flip (a : ι → Bool) (j : ι) := if j = i then !(a j) else a j
  have inv : Function.Involutive flip := by
    intro a
    funext j
    by_cases hj : j = i <;> simp [flip,hj]
  let d (a : ι → Bool) := ∑ j, (a j).toNat * x j
  have diff (a : ι → Bool) : d a ≠ d (flip a) := by
    apply sub_ne_zero.mp
    unfold d
    rw [← sum_sub_distrib, sum_eq_single i]
    · cases ha : a i <;> simp [flip, ha, hi]
    · intro j _ hji
      simp [flip,hji]
    · simp
  let e := inv.toPerm flip
  let z (a : ι → Bool) := if d a = 0 then 1 else (0:ℕ)
  change 2 * (∑ a, z a) ≤ _
  rw [two_mul]
  have hpair (a : ι → Bool) : z (e a) + z a ≤ 1 := by
    have h : d a ≠ d (e a) := diff a
    by_cases hz : d a = 0
    · rw [hz] at h
      simp [z,hz,Ne.symm h]
    · simp [z,hz]; split <;> simp
  have hd := sum_le_sum (s := univ) fun a _ => hpair a
  simpa only [sum_add_distrib, Equiv.sum_comp e z, sum_const, card_univ, smul_eq_mul, mul_one] using hd

/-- Choose one mask that at least halves the currently surviving bad inputs. -/
private theorem halve_bad (f : ι → Ω → K) (B : Ω → Prop) [DecidablePred B]
    (hB : ∀ w, B w → ¬ ∀ i, f i w = 0) :
    ∃ a : ι → Bool, 2 * (∑ w, if (∑ i, (a i).toNat * f i w) = 0 ∧ B w then 1 else 0)
      ≤ (∑ w, if B w then 1 else 0) := by
  classical
  let z (a : ι → Bool) (w : Ω) :=
    if (∑ i, (a i).toNat * f i w) = 0 ∧ B w then 1 else (0:ℕ)
  have h : (∑ a, 2 * ∑ w, z a w) ≤ ∑ _a : ι → Bool, ∑ w, if B w then 1 else 0 := by
    rw [← mul_sum, sum_comm, mul_sum, sum_comm (f := fun (_ : ι → Bool) (w : Ω) =>
      if B w then (1:ℕ) else 0)]
    refine sum_le_sum fun w _ => ?_
    by_cases hw : B w
    · simpa [z,hw] using masks_half (fun i => f i w) (hB w hw)
    · simp [z,hw]
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨a,ha⟩

/-- A single collection of k binary linear tests works for the entire finite
list of inputs. Its false acceptance rate on that list is at most 2^(-k). -/
theorem exists_hash (k : ℕ) (f : ι → Ω → K) :
    ∃ t : Fin k → ι → K, (∀ j i, t j i = 0 ∨ t j i = 1) ∧
      2^k * (∑ w : Ω, if ((∀ j, (∑ i, t j i * f i w) = 0) ∧ ¬ ∀ i, f i w = 0)
        then 1 else 0) ≤ Fintype.card Ω := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => Or.inl rfl, ?_⟩
    rw [pow_zero, one_mul]
    have h : (∑ _ : Ω, (1:ℕ)) = Fintype.card Ω := by simp
    refine le_trans (sum_le_sum fun w _ => ?_) h.le
    split <;> simp
  | succ k ih =>
    obtain ⟨t,ht,he⟩ := ih
    let B (w : Ω) := (∀ j, (∑ i, t j i * f i w) = 0) ∧ ¬ ∀ i, f i w = 0
    let _ : DecidablePred B := fun w => by unfold B; infer_instance
    obtain ⟨a,ha⟩ := halve_bad f B (fun _ hw => hw.2)
    let r (i : ι) := ((a i).toNat : K)
    refine ⟨Fin.cons r t, ?_, ?_⟩
    · intro j i
      cases j using Fin.cases with
      | zero => cases h : a i <;> simp [r,h]
      | succ j => simpa using ht j i
    · rw [pow_succ, mul_assoc]
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, and_assoc]
      exact (Nat.mul_le_mul_left _ ha).trans he

end PHCC

end PartHash


/-! ## Sim -/
section PartSim

/-!
# Distributional simulation of rectangle circuits
The parameter s is held fixed throughout the induction.  Each child uses b+1
additional bits of accuracy, and the spare d(b+1) in s covers the entire depth.
-/
namespace PHCC
open scoped Classical

private def rankBudget (s d : ℕ) := 2 ^ (s ^ (3 * (d+1)))

private theorem nextBudget {s b d k p : ℕ} (hs : k+b+p+2 ≤ s) (hp : 1 < p) :
    let R := rankBudget s d
    1 + R ≤ rankBudget s (d+1) ∧
    1 + (2^b * R)^(p-1) ≤ rankBudget s (d+1) ∧
    (1 + (2^b * (1 + R))^(p-1))^(k+1) ≤ rankBudget s (d+1) := by
  dsimp only
  let E := s ^ (3 * (d+1))
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  have hS : 1 ≤ s := by omega
  have h₁ : 1 + rankBudget s d ≤ 2^(E+1) := by
    change 1 + 2^E ≤ _
    rw [Nat.pow_succ]
    have := Nat.one_le_pow E 2 (by decide)
    omega
  have h₂ : 2^b * (1 + rankBudget s d) ≤ 2^(b+(E+1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ h₁
  let H := (b+(E+1)) * (p-1)
  have h₃ : 1 + (2^b * (1 + rankBudget s d))^(p-1) ≤ 2^(H+1) := by
    have hh : (2^b * (1 + rankBudget s d))^(p-1) ≤ 2^H := by
      dsimp only [H]
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left h₂ _
    rw [Nat.pow_succ]
    have := Nat.one_le_pow H 2 (by decide)
    omega
  have h₄ : (H+1)*(k+1) ≤ s ^ (3*(d+1+1)) := by
    have he₁ : b+(E+1) ≤ E*s := by
      have hh := Nat.mul_le_mul hE (show b+1 ≤ s-1 by omega)
      rw [one_mul, Nat.mul_sub, Nat.mul_one] at hh
      omega
    have he₂ : H+1 ≤ E*s*s := by
      have hh := Nat.mul_le_mul he₁ (show p-1 ≤ s-1 by omega)
      rw [Nat.mul_sub (E*s) s 1, Nat.mul_one] at hh
      have hmul : E*s ≤ E*s*s := Nat.le_mul_of_pos_right _ hS
      unfold H
      omega
    rw [show 3*(d+1+1) = 3*(d+1)+3 by omega, Nat.pow_add, pow_succ, pow_two]
    change _ ≤ E * (s*s*s)
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul he₂ (by omega)
  have hfin : (1 + (2^b * (1 + rankBudget s d))^(p-1))^(k+1) ≤ rankBudget s (d+1) := by
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h₄
  have hmid := (Nat.le_self_pow (Nat.succ_ne_zero k) _).trans hfin
  refine ⟨le_trans ?_ hmid,le_trans ?_ hmid,hfin⟩
  · have hle : rankBudget s d ≤ 2^b * (1 + rankBudget s d) := by
      have := Nat.mul_le_mul_right (1 + rankBudget s d) (Nat.one_le_pow b 2 (by decide))
      omega
    exact Nat.add_le_add_left (hle.trans (Nat.le_self_pow (by omega : p-1 ≠ 0) _)) _
  · exact Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _) _

variable {X Y Ω K ι : Type} [Fintype Ω] [Field K] [DecidableEq K] [Fintype ι]

private theorem one_test (p : ℕ) [Fact p.Prime] [CharP K p] (a : K)
    (ha : frobenius K p a = a) : 1 - a ^ (p-1) = if a = 0 then 1 else 0 := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  by_cases hz : a = 0
  · rw [ite_eq_left hz,hz,zero_pow (by omega : p-1 ≠ 0),sub_zero]
  · have he : a ^ (p-1) = 1 := by
      apply mul_right_cancel₀ hz
      rw [pow_sub_one_mul (by omega : p ≠ 0),one_mul,← frobenius_def]
      exact ha
    rw [ite_eq_right hz,he,sub_self]

private theorem mod_test (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    1 - (n : K) ^ (p-1) = ((decide (n % p = 0)).toNat : K) := by
  rw [one_test p _ (map_natCast (frobenius K p) n)]
  simp only [CharP.cast_eq_zero_iff K p n]
  by_cases h : p ∣ n
  · simp [h,Nat.mod_eq_zero_of_dvd h]
  · simp [h,mt Nat.dvd_of_mod_eq_zero h]

private noncomputable def miss (A : Matrix X Y K) (f : X → Y → Bool) (x : X) (y : Y) : ℕ :=
  if A x y = ((f x y).toNat : K) then 0 else 1

private theorem union_errors (k b : ℕ) (r : Ω → X) (c : Ω → Y)
    (hw : Fintype.card ι ≤ 2^b) (A : ι → Matrix X Y K) (f : ι → X → Y → Bool)
    (he : ∀ i, 2^(k+b+1) * (∑ w, miss (A i) (f i) (r w) (c w)) ≤ Fintype.card Ω)
    (bad : Ω → ℕ) (hb : 2^(k+1) * (∑ w, bad w) ≤ Fintype.card Ω)
    (B : Matrix X Y K) (g : X → Y → Bool)
    (hok : ∀ w, (∀ i, A i (r w) (c w) = ((f i (r w) (c w)).toNat : K)) →
      bad w = 0 → B (r w) (c w) = ((g (r w) (c w)).toNat : K)) :
    2^k * (∑ w, miss B g (r w) (c w)) ≤ Fintype.card Ω := by
  let e (i : ι) (w : Ω) := miss (A i) (f i) (r w) (c w)
  have point (w : Ω) : miss B g (r w) (c w) ≤ bad w + ∑ i, e i w := by
    by_cases hs : (∀ i, A i (r w) (c w) = ((f i (r w) (c w)).toNat : K))
    · by_cases hz : bad w = 0
      · simp [miss,hok w hs hz]
      · unfold miss; split <;> omega
    · obtain ⟨i,hi⟩ := not_forall.mp hs
      have h₀ : e i w = 1 := by simp [e,miss,hi]
      have h₁ : e i w ≤ ∑ j, e j w :=
        Finset.single_le_sum (f := fun j => e j w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      unfold miss; split <;> omega
  have hu : 2^(k+1) * (∑ i, ∑ w, e i w) ≤ Fintype.card Ω := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
    rw [← mul_assoc,← Nat.pow_add,show b+(k+1)=k+b+1 by omega,Finset.mul_sum]
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ht
    exact ht.trans (Nat.mul_le_mul_right _ hw)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun w _ => point w)
  rw [Finset.sum_add_distrib,Finset.sum_comm] at hh
  have hmm := Nat.mul_le_mul_left (2^k) hh
  rw [Nat.pow_succ, mul_comm _ 2, mul_assoc] at hb hu
  rw [mul_add] at hmm
  omega

variable [Fintype X] [Fintype Y]

private noncomputable def zeroTest (p : ℕ) (A : Matrix X Y K) : Matrix X Y K :=
  Matrix.of fun x y => 1 - (A x y)^(p-1)

omit [DecidableEq K] in
private theorem rank_zeroTest (p : ℕ) (A : Matrix X Y K) :
    (zeroTest p A).rank ≤ 1 + A.rank^(p-1) :=
  (rk_not (Matrix.of fun x y => (A x y)^(p-1))).trans
    (Nat.add_le_add_left (rk_pow A _) 1)

private theorem mod_gate (p : ℕ) [Fact p.Prime] [CharP K p]
    (k b R : ℕ) (r : Ω → X) (c : Ω → Y)
    (hw : Fintype.card ι ≤ 2^b) (A : ι → Matrix X Y K) (f : ι → X → Y → Bool)
    (hr : ∀ i, (A i).rank ≤ R)
    (he : ∀ i, 2^(k+b+1) * (∑ w, miss (A i) (f i) (r w) (c w)) ≤ Fintype.card Ω) :
    ∃ B : Matrix X Y K, B.rank ≤ 1 + (2^b * R)^(p-1) ∧
      2^k * (∑ w, miss B (fun x y => decide ((∑ i, (f i x y).toNat) % p = 0))
        (r w) (c w)) ≤ Fintype.card Ω := by
  let S : Matrix X Y K := Matrix.of fun x y => ∑ i, (1:K) * A i x y
  refine ⟨zeroTest p S, (rank_zeroTest p S).trans ?_, ?_⟩
  · apply Nat.add_le_add_left
    exact Nat.pow_le_pow_left ((rk_sum A (fun _ => 1) R hr).trans (Nat.mul_le_mul_right _ hw)) _
  · apply union_errors k b r c hw A f he (fun _ => 0) (by simp)
    intro w good _
    have hh := mod_test (K := K) p (∑ i, (f i (r w) (c w)).toNat)
    simpa only [zeroTest, S, Matrix.of_apply, one_mul, good, Nat.cast_sum] using hh

private theorem and_gate (p : ℕ) [Fact p.Prime] [CharP K p]
    (k b R : ℕ) (r : Ω → X) (c : Ω → Y)
    (hw : Fintype.card ι ≤ 2^b) (A : ι → Matrix X Y K) (f : ι → X → Y → Bool)
    (hr : ∀ i, (A i).rank ≤ R)
    (he : ∀ i, 2^(k+b+1) * (∑ w, miss (A i) (f i) (r w) (c w)) ≤ Fintype.card Ω) :
    ∃ B : Matrix X Y K, B.rank ≤ (1 + (2^b * (1+R))^(p-1))^(k+1) ∧
      2^k * (∑ w, miss B (fun x y => decide (∀ i, f i x y = true))
        (r w) (c w)) ≤ Fintype.card Ω := by
  let V (i : ι) (w : Ω) := 1 - ((f i (r w) (c w)).toNat : K)
  obtain ⟨t,ht,hbad⟩ := exists_hash (k+1) V
  let D (i : ι) : Matrix X Y K := Matrix.of fun x y => 1 - A i x y
  let S (j : Fin (k+1)) : Matrix X Y K := Matrix.of fun x y => ∑ i, t j i * D i x y
  let B : Matrix X Y K := Matrix.of fun x y => ∏ j, zeroTest p (S j) x y
  refine ⟨B, ?_, ?_⟩
  · have hd (i : ι) : (D i).rank ≤ 1+R := (rk_not (A i)).trans (Nat.add_le_add_left (hr i) 1)
    have htest (j : Fin (k+1)) : (zeroTest p (S j)).rank ≤ 1 + (2^b * (1+R))^(p-1) :=
      (rank_zeroTest p (S j)).trans (Nat.add_le_add_left
        (Nat.pow_le_pow_left ((rk_sum D (t j) _ hd).trans (Nat.mul_le_mul_right _ hw)) _) 1)
    simpa only [Fintype.card_fin] using rk_prod (fun j => zeroTest p (S j)) _ htest
  · apply union_errors k b r c hw A f he _ hbad
    intro w good hcost
    have htst (j : Fin (k+1)) : zeroTest p (S j) (r w) (c w) =
        if (∑ i, t j i * V i w) = 0 then 1 else 0 := by
      have hfr : frobenius K p (∑ i, t j i * V i w) = (∑ i, t j i * V i w) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rcases ht j i with h|h <;> simp [h,V]
      simpa only [zeroTest, S, D, Matrix.of_apply, good, V] using one_test p _ hfr
    by_cases h : ∀ i, f i (r w) (c w) = true
    · have hv (i : ι) : V i w = 0 := by simp [V,h]
      simp [B,htst,hv,h]
    · have hv : ¬ ∀ i, V i w = 0 := by
        intro hz
        apply h
        intro i
        have hh := hz i
        cases hh' : f i (r w) (c w) <;> simp [V,hh'] at hh ⊢
      have hfail : ¬ ∀ j, (∑ i, t j i * V i w) = 0 := by
        intro hh
        simp [hv,hh] at hcost
      obtain ⟨j,hj⟩ := not_forall.mp hfail
      have hz : zeroTest p (S j) (r w) (c w) = 0 := by simp [htst,hj]
      simp only [B,Matrix.of_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz]
      simp [h]


private theorem sim_aux (p : ℕ) [Fact p.Prime] [CharP K p] (b d k s : ℕ)
    (r : Ω → X) (c : Ω → Y) {f : X → Y → Bool} (hf : RC p (2^b) d f)
    (hs : k+d*(b+1)+b+p+2 ≤ s) :
    ∃ A : Matrix X Y K, A.rank ≤ rankBudget s d ∧
      2^k * (∑ w, miss A f (r w) (c w)) ≤ Fintype.card Ω := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  induction hf generalizing k with
  | rect d u v =>
    let U (x : X) := ((u x).toNat : K)
    let V (y : Y) := ((v y).toNat : K)
    let B : Matrix X Y K := Matrix.of (fun x y => U x * V y)
    refine ⟨B, (rk_rect U V).trans (Nat.one_le_pow _ _ (by decide)), ?_⟩
    have h0 (x : X) (y : Y) : B x y = ((u x && v y).toNat : K) := by
      cases hx : u x <;> cases hy : v y <;> simp [B,U,V,hx,hy]
    simp [miss,h0]
  | @neg d f _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A,hr,he⟩ := ih k (by omega)
    let B : Matrix X Y K := Matrix.of (fun x y => 1 - A x y)
    have hn := nextBudget (s:=s) (b:=b) (d:=d) (k:=k) (by omega) hp
    refine ⟨B, (rk_not A).trans ((Nat.add_le_add_left hr 1).trans hn.1), ?_⟩
    refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)).trans he
    intro w _
    unfold miss
    by_cases hh : A (r w) (c w) = ((f (r w) (c w)).toNat : K)
    · cases h' : f (r w) (c w) <;> simp [B,hh,h']
    · rw [ite_eq_right hh]; split <;> omega
  | @pad d f _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A,hr,he⟩ := ih k (by omega)
    have hn := nextBudget (s:=s) (b:=b) (d:=d) (k:=k) (by omega) hp
    exact ⟨A,(le_trans hr (by omega : rankBudget s d ≤ 1 + rankBudget s d)).trans hn.1,he⟩
  | @modp d ι _ hw _ f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using (fun i => ih i (k+b+1) (by omega))
    obtain ⟨B,hB,eB⟩ := mod_gate p k b _ r c hw A f hr he
    have hn := nextBudget (s:=s) (b:=b) (d:=d) (k:=k) (by omega) hp
    exact ⟨B,hB.trans hn.2.1,eB⟩
  | @conj d ι _ hw f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using (fun i => ih i (k+b+1) (by omega))
    obtain ⟨B,hB,eB⟩ := and_gate p k b _ r c hw A f hr he
    have hn := nextBudget (s:=s) (b:=b) (d:=d) (k:=k) (by omega) hp
    exact ⟨B,hB.trans hn.2.2,eB⟩

/-- On any finite sample of input pairs, allowing repetitions, there is a
matrix over K that agrees with the circuit on all but a 2^(-k) fraction. -/
theorem sim (p : ℕ) [Fact p.Prime] [CharP K p] (b d k : ℕ)
    (r : Ω → X) (c : Ω → Y) {f : X → Y → Bool} (hf : RC p (2^b) d f) :
    ∃ A : Matrix X Y K, A.rank ≤ 2 ^ ((b+k+d+p+2)^(10*(d+1))) ∧
      2^k * (∑ w, if A (r w) (c w) = ((f (r w) (c w)).toNat : K) then 0 else 1)
        ≤ Fintype.card Ω := by
  let z := b+k+d+p+2
  have h : k+d*(b+1)+b+p+2 ≤ z^2 := by unfold z; nlinarith
  obtain ⟨A,hr,he⟩ := sim_aux (K:=K) p b d k _ r c hf h
  refine ⟨A,hr.trans ?_,he⟩
  unfold rankBudget
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by unfold z; omega : 0 < z) (by omega)

end PHCC

end PartSim


/-! ## Bridge -/
section PartBridge

/-!
From a finite rectangle circuit to a sequence of padded circuits. All sizes,
depths and error estimates here are uniform in the alphabet of the gadget.
-/
namespace PHCC
open Finset
abbrev Bits (n : ℕ) := Fin n → Bool

theorem RC.pull {X Y X' Y' : Type} {f : X → Y → Bool} {p W d : ℕ}
    (h : RC p W d f) (A : X' → X) (B : Y' → Y) :
    RC p W d (fun x y => f (A x) (B y)) := by
  induction h with
  | rect d u v => exact .rect _ (u ∘ A) (v ∘ B)
  | neg _ ih => exact .neg ih
  | conj h f _ ih => exact .conj h (fun i x y => f i (A x) (B y)) ih
  | modp h hp f _ ih => exact .modp h hp (fun i x y => f i (A x) (B y)) ih
  | pad _ ih => exact .pad ih

theorem RC.allow {X Y : Type} {f : X → Y → Bool} {p W d : ℕ}
    (h : RC 0 W d f) : RC p W d f := by
  induction h with
  | rect d u v => exact .rect _ u v
  | neg _ ih => exact .neg ih
  | conj h f _ ih => exact .conj h f ih
  | modp _ hp _ _ _ => exact (hp rfl).elim
  | pad _ ih => exact .pad ih

theorem RC.widen {X Y : Type} {f : X → Y → Bool} {p W W' d : ℕ}
    (h : RC p W d f) (hw : W ≤ W') : RC p W' d f := by
  induction h with
  | rect d u v => exact .rect _ u v
  | neg _ ih => exact .neg ih
  | conj h f _ ih => exact .conj (h.trans hw) f ih
  | modp h hp f _ ih => exact .modp (h.trans hw) hp f ih
  | pad _ ih => exact .pad ih

theorem overlap_le {m} (x y : Bits m) : bitOverlap x y ≤ m := by
  unfold bitOverlap
  calc
    _ ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum (fun i _ => by cases x i && y i <;> decide)
    _ = m := by simp

def orient (F : ℕ → Bool) (n : ℕ) (e : Bool) (j : ℕ) : Bool :=
  if e then F (n-j) else F j

theorem undo_orient {F : ℕ → Bool} {n u q : ℕ} {e : Bool}
    (h : Central (orient F n e) n u q) : Central F n u q := by
  cases e with
  | false => exact h
  | true =>
    intro j hj hj'
    have he := h (n-(j+q)) (by omega) (by omega)
    simp only [orient, ite_true, show n - (n-(j+q)) = j+q by omega,
      show n - (n-(j+q)+q) = j by omega] at he
    exact he.symm

theorem lift_flipped {X Y : Type} (g : X → Y → Bool) (F : ℕ → Bool) (n : ℕ)
    (e : Bool) (x : Fin n → X) (y : Fin n → Y) :
    orient F n e (gadgetWeight (fun a b => g a b ^^ e) x y) = Lift g F n x y := by
  cases e with
  | false => simp [orient, Lift, gadgetWeight]
  | true =>
    have add : gadgetWeight g x y + gadgetWeight (fun a b => g a b ^^ true) x y = n := by
      unfold gadgetWeight
      rw [← Finset.sum_add_distrib]
      have he : ∀ t : Bool, t.toNat + (t ^^ true).toNat = 1 := by decide
      simp only [he, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    simp only [orient,ite_true,Lift]
    congr 1; omega

def Padded (p W d m s : ℕ) (F : ℕ → Bool) (j : ℕ) : Prop :=
  RC p W d (fun x y : Bits m => F (j+s*bitOverlap x y))

theorem padded_circuits {X Y : Type} {g : X → Y → Bool} (hg : DependsOnBoth g)
    {p W d n m s : ℕ} {F : ℕ → Bool} (hs : s = 1 ∨ s = 2)
    (hxor : s = 2 ↔ IsXorGadget g) (h : RC p W d (Lift g F n)) :
    ∃ e : Bool, ∀ j, m ≤ j → j + 2*m ≤ n → Padded p W d m s (orient F n e) j := by
  obtain ⟨s',e,hs',hg',hp⟩ := gadget_padded_reduction g hg
  have : s' = s := by have := hg'.trans hxor.symm; omega
  subst s'
  refine ⟨e, fun j hj hn => ?_⟩
  obtain ⟨A,B,he⟩ := hp m n j hj hn
  have hfun : (fun x y : Bits m => orient F n e (j+s*bitOverlap x y)) =
      fun x y => Lift g F n (A x) (B y) := by
    funext x y; rw [← he x y, lift_flipped]
  unfold Padded
  rw [hfun]
  exact h.pull A B

/-- This is the explicit external geometric input. The field and price
witnesses are independent of the circuit or profile to be lower bounded. -/
def kernelMat {K : Type} [Field K] (m : ℕ) (c : K) : Matrix (Bits m) (Bits m) K :=
  Matrix.of fun x y => c ^ bitOverlap x y

def Geometry (p : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharP K p),
    ∀ m : ℕ, 64 ≤ m → ∀ c : K, c ≠ 0 → c ≠ 1 → ∃ P, PriceRules m (kernelMat m c) P

theorem rigid_nat {K : Type} [Field K] (l : ℕ) (hl : 64 ≤ l^2)
    {c : K} {P} (hp : PriceRules ((l^2 : ℕ) : ℝ) (kernelMat (l^2) c) P)
    (A : Matrix (Bits (l^2)) (Bits (l^2)) K)
    (he : 2^32 * supportCount (kernelMat (l^2) c - A) ≤ 2^(2*(l^2))) :
    2^l < A.rank := by
  have he' : supportCount (kernelMat (l^2) c - A) ≤ 2^(2*(l^2)-32) := by
    apply Nat.le_of_mul_le_mul_left (c:=2^32)
    · rwa [← pow_add, Nat.add_sub_of_le (show 32 ≤ 2*(l^2) by omega)]
    · positivity
  have hr : (1:ℝ) ≤ ((l^2:ℕ):ℝ) / 64 := by
    have h64 : (64:ℝ) ≤ ((l^2:ℕ):ℝ) := by exact_mod_cast hl
    linarith
  have h := price_rigidity hp (H:=1) le_rfl hr A
  have hcast : (2:ℝ)*((l^2:ℕ):ℝ) - 32 * 1 = ((2*(l^2)-32:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 32 ≤ 2*(l^2) by omega),Nat.cast_mul]; norm_num
  rw [hcast,Real.rpow_natCast,mul_one,Nat.cast_pow,Real.sqrt_sq (by positivity),
      Real.rpow_natCast] at h
  have hrank := h (by exact_mod_cast he')
  exact_mod_cast hrank
end PHCC

end PartBridge


/-! ## Recovery -/
section PartRecovery

/-! Distributional recovery: one approximating matrix per shift, with error
measured on the *same* uniform set of pairs. This avoids a minimax theorem
and the need to boost a distribution of low-rank witnesses. -/

namespace PHCC
open Finset

variable {K : Type} [Field K] [DecidableEq K]

def wrong {m : ℕ} (A : Matrix (Bits m) (Bits m) K)
    (G : Bits m → Bits m → K) (w : Bits m × Bits m) : ℕ :=
  if A w.1 w.2 = G w.1 w.2 then 0 else 1

/-- A union bound for weighted sums. The support count counts changed entries. -/
theorem combine_shifts {m r b : ℕ}
    (A : Fin r → Matrix (Bits m) (Bits m) K)
    (G : Fin r → Bits m → Bits m → K) (c : Fin r → K)
    (M : Matrix (Bits m) (Bits m) K)
    (hval : ∀ x y, ∑ i, c i * G i x y = M x y)
    (herr : ∀ i, 2^(b+32) * (∑ w, wrong (A i) (G i) w) ≤
        Fintype.card (Bits m × Bits m)) (hr : r ≤ 2^b) :
    2^32 * supportCount (M - ∑ i, c i • A i) ≤ 2^(2*m) := by
  classical
  let E := M - ∑ i, c i • A i
  have hsupport : supportCount E ≤ ∑ i, ∑ w, wrong (A i) (G i) w := by
    unfold supportCount
    rw [Finset.card_filter, Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro w _
    by_cases hw : ∀ i, A i w.1 w.2 = G i w.1 w.2
    · have hz : E w.1 w.2 = 0 := by
        simp only [E,Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul,hw]
        rw [hval,sub_self]
      simp [hz]
    · push Not at hw
      obtain ⟨i,hi⟩ := hw
      have h1 : wrong (A i) (G i) w = 1 := ite_eq_right hi
      refine le_trans (b := wrong (A i) (G i) w) ?_
        (Finset.single_le_sum (fun j _ => Nat.zero_le (wrong (A j) (G j) w)) (mem_univ i))
      rw [h1]
      split <;> simp
  have hcard : Fintype.card (Bits m × Bits m) = 2^(2*m) := by
    simp [Bits,two_mul,pow_add]
  apply Nat.le_of_mul_le_mul_left (c := 2^b) _ (by positivity)
  rw [← Nat.mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_left _ hsupport).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => herr i)).trans ?_
  rw [hcard,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hr

def ApproxShifts (K : Type) [Field K] [DecidableEq K] (m s b B : ℕ)
    (F : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j ≤ hi → ∃ A : Matrix (Bits m) (Bits m) K, A.rank ≤ 2^B ∧
    2^(b+32) * (∑ w, wrong A (fun x y => ((F (j+s*bitOverlap x y)).toNat : K)) w) ≤
      Fintype.card (Bits m × Bits m)

/-- The actual short lower bound. The logarithm of the rank budget B plus
the log of the number of summands b must exceed the square root of m,
unless the profile has a short period. -/
theorem period_of_approximants [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {B b l m s a n : ℕ} {F : ℕ → Bool} (h : ApproxShifts K m s b B F (2*m) (n-2*m))
    (price : ∀ c : K, c ≠ 0 → c ≠ 1 → ∃ P, PriceRules m (kernelMat m c) P)
    (hm : m = l^2) (hl : 64 ≤ m) (hb : m+1 ≤ 2^b) (hrank : b+B ≤ l)
    (hs : s=1 ∨ s=2) (ha : m+1 ≤ p^a) : Central F n (5*m) (s*p^a) := by
  rcases window_alternative (fun j => ((F j).toNat : K)) m s (2*m) (n-2*m) p a ha with
    ⟨c,r,j,t,hc,hc',hr,hj,he⟩ | hper
  · exfalso
    have hA := fun i => h (j i) (hj i).1 (hj i).2
    choose A hA' using hA
    let G : Fin r → Bits m → Bits m → K := fun i x y =>
      ((F (j i+s*bitOverlap x y)).toNat : K)
    have hv : ∀ x y, ∑ i, t i * G i x y = kernelMat m c x y := by
      intro x y
      exact he ⟨bitOverlap x y, Nat.lt_succ_of_le (overlap_le x y)⟩
    have err := combine_shifts A G t (kernelMat m c) hv (fun i => (hA' i).2) (hr.trans hb)
    have small : (∑ i, t i • A i).rank ≤ 2^l := by
      apply (rank_sum_smul A t (2^B) (fun i => (hA' i).1)).trans
      rw [Fintype.card_fin]
      apply (Nat.mul_le_mul_right (2^B) (hr.trans hb)).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hrank
    obtain ⟨P,hp⟩ := price c hc hc'
    subst m
    exact (not_lt_of_ge small) (rigid_nat l hl hp _ err)
  · intro j hj hj'
    have hlen : s*(m+1) ≤ 3*m := by rcases hs with rfl|rfl <;> omega
    have he := hper j (by omega) (by omega)
    cases h1 : F j <;> cases h2 : F (j + s * p ^ a) <;> simp_all only
      [Bool.toNat_false,Bool.toNat_true,Nat.cast_one,Nat.cast_zero,
       zero_ne_one,one_ne_zero]
end PHCC

end PartRecovery


/-! ## Growth -/
section PartGrowth

/-!
Polylogarithmic bounds for the nonuniform circuit families in Section 4.
The additive two keeps the logarithmic base uniformly above one.
-/

namespace PHCC

open Filter

/-- An eventually polylogarithmic function of the input length. -/
def PL (a : ℕ → ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, a n ≤ (Nat.log 2 n + 2)^k

namespace PL

variable {a b : ℕ → ℕ}

theorem const (c : ℕ) : PL (fun _ => c) := by
  refine ⟨c, Eventually.of_forall fun n => ?_⟩
  exact (Nat.lt_pow_self (by omega : 1 < Nat.log 2 n + 2)).le

theorem base : PL (fun n => Nat.log 2 n + 2) := by
  refine ⟨1, Eventually.of_forall fun n => ?_⟩
  exact (Nat.pow_one _).symm.le

theorem mono (ha : PL a) (h : ∀ᶠ n in atTop, b n ≤ a n) : PL b := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, ?_⟩
  filter_upwards [h, hk] with n hn hn'
  exact hn.trans hn'

theorem add (ha : PL a) (hb : PL b) : PL (fun n => a n + b n) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  refine ⟨max i j + 1, ?_⟩
  filter_upwards [hi, hj] with n hn hn'
  have hp : 0 < Nat.log 2 n + 2 := by omega
  have h₁ := hn.trans (Nat.pow_le_pow_right hp (le_max_left i j))
  have h₂ := hn'.trans (Nat.pow_le_pow_right hp (le_max_right i j))
  rw [Nat.pow_succ]
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

theorem mul (ha : PL a) (hb : PL b) : PL (fun n => a n * b n) := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  refine ⟨i + j, ?_⟩
  filter_upwards [hi, hj] with n hn hn'
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hn hn'

theorem pow (ha : PL a) (k : ℕ) : PL (fun n => (a n)^k) := by
  obtain ⟨i, hi⟩ := ha
  refine ⟨i * k, ?_⟩
  filter_upwards [hi] with n hn
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left hn k

/-- Each fixed power of the shifted logarithm is eventually at most n.
Evaluate polynomial versus exponential growth at log₂(n) + 2. -/
theorem small (ha : PL a) : ∀ᶠ n in atTop, a n ≤ n := by
  obtain ⟨k, hk⟩ := ha
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  filter_upwards [hk, eventually_ge_atTop (2^N : ℕ)] with n hn hn'
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn'
  have hp : n ≠ 0 := by
    have : 0 < (2 : ℕ)^N := by positivity
    omega
  refine hn.trans (le_trans ?_ (Nat.pow_log_le_self 2 hp))
  have h := hN (Nat.log 2 n + 2) (by omega)
  have he : ((↑(Nat.log 2 n + 2) : ℝ))^k < (2 : ℝ)^(Nat.log 2 n) := by
    have ht := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^(Nat.log 2 n + 2))).mp h
    rw [pow_add] at ht
    linarith
  exact_mod_cast he.le

theorem log (a : ℕ → ℕ) (ha : ∀ᶠ n in atTop, a n ≤ n) :
    PL (fun n => Nat.log 2 (a n) + 2) := by
  apply base.mono
  filter_upwards [ha] with n hn
  exact Nat.add_le_add_right (Nat.log_mono_right hn) 2

/-- Powers of a linearly shifted input length with polylogarithmic exponent
are bounded by two to a polylogarithmic power. -/
theorem exponential (ha : PL a) (c : ℕ) :
    ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop, (n + c + 2)^(a n) ≤ 2^(b n) := by
  refine ⟨_, base.mul ha, ?_⟩
  filter_upwards [eventually_ge_atTop (c + 2)] with n hn
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [Nat.pow_succ]
  omega

end PL

/-- A prime power covers any positive target within a factor of the prime. -/
theorem prime_cover (p m : ℕ) (hp : p.Prime) :
    ∃ a : ℕ, m + 1 ≤ p^a ∧ p^a ≤ p * (m + 1) := by
  refine ⟨(Nat.log p (m + 1)).succ, (Nat.lt_pow_succ_log_self hp.one_lt _).le, ?_⟩
  rw [Nat.pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))

end PHCC

end PartGrowth


/-! ## Lower -/
section PartLower

/-!
# From rectangle circuits to periods
For fixed p and a concrete depth d, take the square of a polylogarithm
as the window scale. The chosen error covers the entire window in one union
bound. All parameter choices are independent of the profile.
-/
namespace PHCC
open Filter

/-- One unit of slack for each shift in a length-(m+1) window. -/
def budget (p d b : ℕ) := (b+(b+32)+d+p+2)^(10*(d+1))
def scale (p d b : ℕ) := (b + budget p d b + 8)^2

theorem finite_lower {X Y : Type} {g : X → Y → Bool} (hg : DependsOnBoth g)
    {s p n d b m a : ℕ} {F : ℕ → Bool} (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (hc : RC p (2^b) d (Lift g F n))
    (hm : m = scale p d b) (hw : m+1 ≤ 2^b) (ha : m+1 ≤ p^a) :
    Central F n (5*m) (s*p^a) := by
  classical
  by_cases hsize : 2*m ≤ n
  · obtain ⟨K,hK,halg,hchar,hprice⟩ := geo
    let _ : Field K := hK
    let _ : IsAlgClosed K := halg
    let _ : CharP K p := hchar
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨e,he⟩ := padded_circuits (m:=m) hg hs hx hc
    apply undo_orient (e:=e)
    have hlarge : 64 ≤ m := by
      rw [hm,scale]
      exact Nat.pow_le_pow_left (show 8 ≤ b + budget p d b + 8 by omega) 2
    apply period_of_approximants (K:=K) (B:=budget p d b) (p:=p)
      _ (hprice m hlarge) hm hlarge hw (by omega) hs ha
    intro j hj hj'
    exact sim (K:=K) p b d (b+32) (Prod.fst : Bits m × Bits m → Bits m)
      Prod.snd (he j (by omega) (by omega))
  · intro j h₁ h₂; omega

/-- The functions are indexed by the number of uses of a fixed gadget.
As usual a finite initial segment of lengths does not matter. -/
def QRect {X Y : Type} (p : ℕ) (g : X → Y → Bool) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧ ∀ᶠ n in atTop, RC p (2^(b n)) d (Lift g (F n) n)

def PolyRect {X Y : Type} (p : ℕ) (g : X → Y → Bool) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ d C : ℕ, ∀ᶠ n in atTop, RC p ((n+2)^C) d (Lift g (F n) n)

def ShortPeriod (F : ℕ → ℕ → Bool) (s : ℕ) : Prop :=
  ∃ u : ℕ → ℕ, PL u ∧ ∀ᶠ n in atTop, Central (F n) n (u n) s

def PrimePeriod (F : ℕ → ℕ → Bool) (s p : ℕ) : Prop :=
  ∃ u a : ℕ → ℕ, PL u ∧ PL (fun n => p^(a n)) ∧
    ∀ᶠ n in atTop, Central (F n) n (u n) (s*p^(a n))

variable {X Y : Type} {g : X → Y → Bool} {F : ℕ → ℕ → Bool} {s p : ℕ}

theorem poly_to_q (h : PolyRect p g F) : QRect p g F := by
  obtain ⟨d,C,hc⟩ := h
  obtain ⟨b,hb,hw⟩ := (PL.const C).exponential 0
  refine ⟨d,b,hb,?_⟩
  filter_upwards [hc,hw] with n hd hn
  exact hd.widen hn

theorem mod_necessary (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (h : QRect p g F) : PrimePeriod F s p := by
  obtain ⟨d,B,hB,hc⟩ := h
  let b := fun n => B n + (Nat.log 2 n + 2)
  have hb : PL b := hB.add PL.base
  let m := fun n => scale p d (b n)
  have hbud : PL (fun n => budget p d (b n)) :=
    ((((hb.add (hb.add (PL.const 32))).add (PL.const d)).add
      (PL.const p)).add (PL.const 2)).pow _
  have hm : PL m := ((hb.add hbud).add (PL.const 8)).pow 2
  choose a ha using fun n => prime_cover p (m n) hp
  have hq : PL (fun n => p^(a n)) :=
    ((PL.const p).mul (hm.add (PL.const 1))).mono (Eventually.of_forall fun n => (ha n).2)
  refine ⟨_,a,(PL.const 5).mul hm,hq,?_⟩
  filter_upwards [hm.small,hc] with n hn hcir
  have hw : m n + 1 ≤ 2^(b n) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    refine le_trans (by omega : m n + 1 ≤ 2^(Nat.log 2 n).succ)
      (Nat.pow_le_pow_right (by decide) (by unfold b; omega))
  exact finite_lower hg hs hx hp geo
    (hcir.widen (Nat.pow_le_pow_right (by decide) (by unfold b; omega : B n ≤ b n)))
    rfl hw (ha n).1

theorem allow_mod (p : ℕ) (h : QRect 0 g F) : QRect p g F := by
  obtain ⟨d,b,hb,hc⟩ := h
  exact ⟨d,b,hb,hc.mono fun _ hn => hn.allow⟩

theorem intersect_periods (hs : 0 < s) (h2 : PrimePeriod F s 2)
    (h3 : PrimePeriod F s 3) : ShortPeriod F s := by
  obtain ⟨u,a,hu,ha,pa⟩ := h2
  obtain ⟨v,b,hv,hb,pb⟩ := h3
  have size := (((hu.add hv).add ((PL.const s).mul (ha.add hb))).add (hu.add hv)).small
  refine ⟨_,hu.add hv,?_⟩
  filter_upwards [pa,pb,size] with n hα hβ hsize
  intro j hj hj'
  have hcop : (2^a n).Coprime (3^b n) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  apply coprime_periods (F n) (u n + v n) (n-(u n+v n)) s (2^a n) (3^b n)
    hs (by positivity) (by positivity) hcop (by omega) _ _ j hj (by omega)
  · intros; apply hα <;> omega
  · intros; apply hβ <;> omega

theorem ph_necessary (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo2 : Geometry 2) (geo3 : Geometry 3)
    (h : QRect 0 g F) : ShortPeriod F s :=
  intersect_periods (by omega)
    (mod_necessary hg hs hx Nat.prime_two geo2 (allow_mod 2 h))
    (mod_necessary hg hs hx Nat.prime_three geo3 (allow_mod 3 h))

end PHCC

end PartLower


/-! ## ModCount -/
section PartModCount

/-! Counting modulo a prime power by the base-p digits of the weight. -/
namespace PHCC
open Finset

private lemma choose_digit {p : ℕ} (hp : p.Prime) (z i : ℕ) :
    z.choose (p ^ i) % p = z / p ^ i % p := by
  let : Fact p.Prime := ⟨hp⟩
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := z) (p := p)
      (k := p ^ (i+1))
    unfold Nat.ModEq at h
    rw [h, Nat.pow_succ', Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ hp.pos, ih, Nat.div_div_eq_div_mul]

private lemma modpow_iff_digits (p z k a : ℕ) :
    z % p ^ a = k % p ^ a ↔ ∀ i : Fin a, z / p ^ i.val % p = k / p ^ i.val % p := by
  induction a with
  | zero => simp [Nat.mod_one]
  | succ a ih =>
    rw [Fin.forall_fin_succ']
    change _ ↔ (∀ i : Fin a, z / p ^ i.val % p = k / p ^ i.val % p) ∧
      z / p ^ a % p = k / p ^ a % p
    rw [← ih]
    constructor
    · intro h
      rw [pow_succ] at h
      exact ⟨by simpa only [Nat.mod_mul_right_mod] using
          congrArg (fun x => x % p ^ a) h,
        by simpa only [Nat.mod_mul_right_div_self] using
          congrArg (fun x => x / p ^ a) h⟩
    · rintro ⟨h₁, h₂⟩
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := k), h₁, h₂]

private lemma bool_count {ι : Type} (s : Finset ι) (f : ι → Bool) :
    ∑ i ∈ s, (f i).toNat = (s.filter fun i => f i = true).card := by
  rw [card_filter]
  exact sum_congr rfl fun i _ => by cases f i <;> simp

/-- Counting the all-true subsets of cardinality t. -/
private lemma subset_count {n : ℕ} (t : ℕ) (f : Fin n → Bool) :
    (∑ S : ↥(powersetCard t (univ : Finset (Fin n))),
      (decide (∀ i : ↥S.val, f i.val = true)).toNat) =
    (∑ i, (f i).toNat).choose t := by
  rw [sum_coe_sort (powersetCard t (univ : Finset (Fin n))) (fun S => (decide (∀ i : ↥S, f i.val = true)).toNat),
    bool_count _ (fun S : Finset (Fin n) => decide (∀ i : ↥S, f i.val = true)), bool_count univ f,
    ← card_powersetCard]
  congr 1
  ext S
  simp [mem_powersetCard, Finset.subset_iff, and_comm]

private lemma offset_test {p : ℕ} (hp : p.Prime) (z t : ℕ) :
    (z + (p - t % p)) % p = 0 ↔ z % p = t % p := by
  have h : t % p + (p - t % p) = p := Nat.add_sub_of_le (Nat.mod_lt t hp.pos).le
  trans (z + (p - t % p) ≡ t % p + (p - t % p) [MOD p])
  · unfold Nat.ModEq
    rw [h, Nat.mod_self]
  · constructor
    · intro hz
      have := Nat.ModEq.add_right_cancel' (p - t % p) hz
      simpa only [Nat.ModEq, Nat.mod_mod] using this
    · intro hz
      apply Nat.ModEq.add_right
      simpa only [Nat.ModEq, Nat.mod_mod] using hz

variable {X Y : Type}

/-- A modular gate can test any residue by adding fewer than or equal to p ones. -/
private lemma rc_mod_test {p W d : ℕ} {ι : Type} [Fintype ι]
    (hp : p.Prime) (f : ι → X → Y → Bool) (hf : ∀ i, RC p W d (f i))
    (hw : Fintype.card ι + p ≤ W) (t : ℕ) :
    RC p W (d + 1) (fun x y => decide ((∑ i, (f i x y).toNat) % p = t % p)) := by
  let F : (ι ⊕ Fin (p - t % p)) → X → Y → Bool :=
    Sum.elim f (fun _ _ _ => true)
  have bound : Fintype.card (ι ⊕ Fin (p - t % p)) ≤ W := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hF : ∀ i, RC p W d (F i) := by
    rintro (i | _)
    · exact hf i
    · exact RC.rect d (fun _ => true) (fun _ => true)
  have gate := RC.modp bound hp.ne_zero F hF
  refine Eq.mp (congrArg (RC p W (d+1)) ?_) gate
  funext x y
  simp only [Fintype.sum_sum_type, F, Sum.elim_inl, Sum.elim_inr,
    Bool.toNat_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    offset_test hp]

/-- One layer of conjunctions enumerates the t-subsets. -/
private lemma rc_choose_test {n p W d t : ℕ} (hp : p.Prime)
    (f : Fin n → X → Y → Bool) (hf : ∀ i, RC p W d (f i))
    (hn : n ≤ W) (hw : n.choose t + p ≤ W) (k : ℕ) :
    RC p W (d + 2) (fun x y => decide ((∑ i, (f i x y).toNat).choose t % p = k % p)) := by
  let I := powersetCard t (univ : Finset (Fin n))
  let F : ↥I → X → Y → Bool :=
    fun S x y => decide (∀ i : ↥S.val, f i.val x y = true)
  have bound : Fintype.card ↥I + p ≤ W := by
    simpa only [I, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] using hw
  have hF : ∀ i, RC p W (d+1) (F i) := by
    intro S
    refine RC.conj ?_ (fun i : ↥S.val => f i.val) (fun i => hf i.val)
    simpa using (card_le_univ S.val).trans (by simpa using hn)
  have gate := rc_mod_test hp F hF bound k
  refine Eq.mp (congrArg (RC p W (d+2)) ?_) gate
  funext x y
  dsimp only [F, I]
  rw [subset_count t (fun i => f i x y)]

private lemma modpow_width {n p q t : ℕ} (ht : t ≤ q) :
    n.choose t + p ≤ (n + p + 2) ^ (q + 1) := by
  let B := n + p + 2
  have hB : 0 < B := by unfold B; omega
  have h₁ : n.choose t ≤ B ^ q := (Nat.choose_le_pow n t).trans
    ((Nat.pow_le_pow_left (show n ≤ B by unfold B; omega) t).trans
      (Nat.pow_le_pow_right hB ht))
  have h₂ : p ≤ B ^ q * p := Nat.le_mul_of_pos_left p (pow_pos hB q)
  calc
    _ ≤ B ^ q + B ^ q * p := Nat.add_le_add h₁ h₂
    _ = B ^ q * (1 + p) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ B ^ q * B := Nat.mul_le_mul_left _ (by unfold B; omega)
    _ = _ := (pow_succ B q).symm

/-- The base-p digit tests take three layers, also for the trivial modulus p^0. -/
theorem rc_modpow {n p d a W : ℕ} (hp : Nat.Prime p)
    (f : Fin n → X → Y → Bool) (hf : ∀ i, RC p W d (f i))
    (hw : (n+p+2)^(p^a+1) ≤ W) (k : ℕ) :
    RC p W (d+3) (fun x y => decide ((∑ i, (f i x y).toNat) % p^a = k % p^a)) := by
  have hn : n ≤ W := (show n ≤ n+p+2 by omega).trans
    ((Nat.le_self_pow (Nat.succ_ne_zero (p^a)) _).trans hw)
  have ha : Fintype.card (Fin a) ≤ W := by
    rw [Fintype.card_fin]
    have hap : a ≤ p ^ a := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le a)
    exact hap.trans (((Nat.lt_two_pow_self (n := p ^ a)).le).trans
      (((Nat.pow_le_pow_left (show 2 ≤ n+p+2 by omega) (p ^ a)).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))).trans hw))
  let F : Fin a → X → Y → Bool := fun i x y =>
    decide ((∑ j, (f j x y).toNat).choose (p ^ i.val) % p = k / p ^ i.val % p)
  have hF : ∀ i, RC p W (d+2) (F i) := by
    intro i
    exact rc_choose_test hp f hf hn
      ((modpow_width (Nat.pow_le_pow_right hp.pos i.isLt.le)).trans hw)
      (k / p ^ i.val)
  have gate := RC.conj ha F hF
  refine Eq.mp (congrArg (RC p W (d+3)) ?_) gate
  funext x y
  simp only [F, decide_eq_true_eq, choose_digit hp, modpow_iff_digits p _ _ a]

end PHCC

end PartModCount


/-! ## Upper -/
section PartUpper

/-!
# Rectangular circuits from a central period

A weight is represented by its residue and the two threshold profiles, one
counting ones and one counting zeros. All information outside the central
interval is exact. Every gate is built in the inductive circuit model RC.
-/

namespace PHCC
namespace Upper

open Finset

variable {A B X Y : Type} {p W d n u s q : ℕ}

theorem up {f : A → B → Bool} {e : ℕ} (h : RC p W d f) (he : d ≤ e) :
    RC p W e f := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact RC.pad ih

theorem constant (b : Bool) : RC p W d (fun (_ : A) (_ : B) => b) := by
  simpa using (RC.rect (p := p) (W := W) d (fun _ : A => b) (fun _ : B => true))

theorem both {f g : A → B → Bool} (hw : 2 ≤ W)
    (hf : RC p W d f) (hg : RC p W d g) :
    RC p W (d+1) (fun x y => f x y && g x y) := by
  let z := fun i : Bool => if i then f else g
  have hz : ∀ i, RC p W d (z i) := by
    intro i
    cases i
    · exact hg
    · exact hf
  have h := RC.conj (by simpa using hw : Fintype.card Bool ≤ W) z hz
  convert h using 1
  funext x y
  simp [z, and_comm]

theorem anyOf {ι : Type} [Fintype ι] (hw : Fintype.card ι ≤ W)
    (f : ι → A → B → Bool) (hf : ∀ i, RC p W d (f i)) :
    RC p W (d+3) (fun x y => decide (∃ i, f i x y = true)) := by
  have h := RC.neg (RC.conj hw (fun i x y => !(f i x y)) (fun i => RC.neg (hf i)))
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp

theorem test {f : A → B → Bool} (hf : RC p W d f) (b : Bool) :
    RC p W (d+1) (fun x y => decide (f x y = b)) := by
  cases b
  · simpa using RC.neg hf
  · simpa using RC.pad hf

/-- A function of a short local message and the other input uses one
rectangle per possible message. -/
theorem localMessage [Fintype X] (hw : Fintype.card X ≤ W)
    (a : A → X) (v : X → B → Bool) :
    RC p W 3 (fun x y => v (a x) y) := by
  classical
  have h := anyOf (p := p) (d := 0) hw (fun i x y => decide (a x = i) && v i y)
    (fun i => RC.rect 0 (fun x => decide (a x = i)) (v i))
  convert h using 1
  funext x y
  simp

theorem coordinate [Fintype X] (hw : Fintype.card X ≤ W)
    (g : X → Y → Bool) (i : Fin n) :
    RC p W 3 (fun (x : Fin n → X) (y : Fin n → Y) => g (x i) (y i)) :=
  localMessage hw (fun x : Fin n → X => x i) (fun a (y : Fin n → Y) => g a (y i))

theorem weight_card (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) :
    gadgetWeight g x y = #(univ.filter fun i => g (x i) (y i) = true) := by
  rw [gadgetWeight, card_filter]
  refine sum_congr rfl fun i _ => ?_
  cases g (x i) (y i) <;> rfl

theorem weight_bound (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) :
    gadgetWeight g x y ≤ n := by
  rw [weight_card]
  simpa using card_le_univ (univ.filter fun i => g (x i) (y i) = true)

theorem weight_neg (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) :
    gadgetWeight (fun a b => !(g a b)) x y = n - gadgetWeight g x y := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => g (x i) (y i) = true)
  simp at h
  rw [weight_card, weight_card]
  simp
  omega

/-- Certify a threshold by guessing a set of coordinates that are all one. -/
private theorem threshold [Fintype X] (g : X → Y → Bool)
    (hx : Fintype.card X ≤ W) (hn : n ≤ W) (k : ℕ) (hw : n^k ≤ W) :
    RC p W 7 (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (k ≤ gadgetWeight g x y)) := by
  let T := (univ : Finset (Fin n)).powersetCard k
  have ht : Fintype.card ↥T ≤ W := by
    rw [Fintype.card_coe, show T = _ from rfl, card_powersetCard, card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow n k).trans hw
  let f := fun (S : ↥T) (x : Fin n → X) (y : Fin n → Y) =>
    decide (∀ i : ↥S.val, g (x i.val) (y i.val) = true)
  have hf : ∀ S, RC p W 4 (f S) := by
    intro S
    have hs : Fintype.card ↥S.val ≤ W := by
      rw [Fintype.card_coe]
      exact (card_le_univ S.val).trans (by simpa using hn)
    exact RC.conj hs (fun i (x : Fin n → X) (y : Fin n → Y) => g (x i.val) (y i.val)) (fun i => coordinate hx g i.val)
  have h := anyOf ht f hf
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, weight_card, f]
  constructor
  · intro hk
    obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq hk
    exact ⟨⟨S, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩,
      fun i => (mem_filter.mp (hsub i.property)).2⟩
  · rintro ⟨S, hs⟩
    have hcard := (mem_powersetCard.mp S.property).2
    rw [← hcard]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hs ⟨i,hi⟩⟩

/-- Agreement on all threshold tests up to and including u. -/
private def agrees (u w z : ℕ) : Bool :=
  decide (∀ k : Fin (u+1), decide (k.val ≤ w) = decide (k.val ≤ z))

private theorem profile (w : A → B → ℕ) (hu : u+1 ≤ W)
    (ht : ∀ k ≤ u, RC p W d (fun x y => decide (k ≤ w x y))) (z : ℕ) :
    RC p W (d+2) (fun x y => agrees u (w x y) z) := by
  have h := RC.conj (by simpa using hu : Fintype.card (Fin (u+1)) ≤ W)
    (fun k x y => decide (decide (k.val ≤ w x y) = decide (k.val ≤ z)))
    (fun k => test (ht k.val (by omega)) _)
  convert h using 1
  funext x y
  simp [agrees]

private theorem agrees_iff {w z : ℕ} :
    agrees u w z = true ↔ w = z ∨ (u ≤ w ∧ u ≤ z) := by
  simp only [agrees, decide_eq_true_eq, decide_eq_decide]
  constructor
  · intro h
    by_cases hw : w < u
    · have h₁ := h ⟨w+1, by omega⟩
      have h₂ := h ⟨w, by omega⟩
      simp only at h₁ h₂
      omega
    by_cases hz : z < u
    · have h₁ := h ⟨z+1, by omega⟩
      have h₂ := h ⟨z, by omega⟩
      simp only at h₁ h₂
      omega
    omega
  · intro h k
    omega

/-- The parity of a sum of XORs is determined by the two local parities. -/
private theorem xor_sum (a b : Fin n → Bool) (S : Finset (Fin n)) :
    (∑ i ∈ S, (a i ^^ b i).toNat) ≡
      (∑ i ∈ S, (a i).toNat) + (∑ i ∈ S, (b i).toNat) [MOD 2] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi, Nat.add_add_add_comm]
    exact Nat.ModEq.add (by cases a i <;> cases b i <;> decide) ih

private theorem parity (g : X → Y → Bool) (hg : IsXorGadget g)
    (hW : 2 ≤ W) (z : ℕ) :
    RC p W 3 (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (gadgetWeight g x y % 2 = z % 2)) := by
  obtain ⟨a, b, hab⟩ := hg
  let msg := fun x : Fin n → X =>
    (⟨(∑ i, (a (x i)).toNat) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
  let v := fun (k : Fin 2) (y : Fin n → Y) =>
    decide ((k.val + ∑ i, (b (y i)).toNat) % 2 = z % 2)
  have h := localMessage (p := p) (by simpa using hW : Fintype.card (Fin 2) ≤ W) msg v
  convert h using 1
  funext x y
  have hsum := xor_sum (fun i => a (x i)) (fun i => b (y i)) univ
  simp only [Nat.ModEq] at hsum
  simp only [gadgetWeight, hab, hsum, v, msg, Nat.mod_add_mod]

private theorem equalOnCenter (F : ℕ → Bool) (hc : Central F n u q)
    {w z : ℕ} (hw : u ≤ w) (hz : z + u ≤ n) (hle : w ≤ z)
    (he : w ≡ z [MOD q]) : F w = F z := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp he
  have heq : z = w + q * k := by omega
  rw [heq] at hz ⊢
  clear heq he hk hle
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hz ⊢
    exact (ih (by omega)).trans (hc _ (by omega) hz)

private def sameClass (n u q w z : ℕ) : Bool :=
  (agrees u w z && agrees u (n-w) (n-z)) && decide (w % q = z % q)

private theorem sameClass_refl (w : ℕ) : sameClass n u q w w = true := by
  simp [sameClass, agrees]

private theorem sameClass_sound (F : ℕ → Bool) (hc : Central F n u q)
    {w z : ℕ} (hw : w ≤ n) (hz : z ≤ n) (h : sameClass n u q w z = true) :
    F w = F z := by
  simp only [sameClass, Bool.and_eq_true, agrees_iff, decide_eq_true_eq] at h
  rcases h with ⟨⟨hl, hr⟩, hm⟩
  by_cases he : w = z
  · rw [he]
  rcases le_total w z with hle | hle
  · exact equalOnCenter F hc (by omega) (by omega) hle hm
  · exact (equalOnCenter F hc (by omega) (by omega) hle hm.symm).symm

/-- Synthesize a function from its residue test and both threshold profiles. -/
private theorem assemble (g : X → Y → Bool) (F : ℕ → Bool)
    (hc : Central F n u q) (hn : n+1 ≤ W) (hu : u+1 ≤ W) (hW : 2 ≤ W)
    (ht : ∀ k ≤ u, RC p W d (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (k ≤ gadgetWeight g x y)))
    (hz : ∀ k ≤ u, RC p W d (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (k ≤ n - gadgetWeight g x y)))
    (hr : ∀ z : ℕ, RC p W (d+3) (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (gadgetWeight g x y % q = z % q))) :
    RC p W (d+8) (Lift g F n) := by
  let f := fun (z : Fin (n+1)) (x : Fin n → X) (y : Fin n → Y) =>
    sameClass n u q (gadgetWeight g x y) z.val && F z.val
  have hf : ∀ z, RC p W (d+5) (f z) := by
    intro z
    have hl := profile (fun (x : Fin n → X) (y : Fin n → Y) => gadgetWeight g x y) hu ht z.val
    have hh := profile (fun (x : Fin n → X) (y : Fin n → Y) => n - gadgetWeight g x y)
      hu hz (n - z.val)
    exact both hW (both hW (both hW hl hh) (hr z.val)) (constant (F z.val))
  have h := anyOf (by simpa using hn : Fintype.card (Fin (n+1)) ≤ W) f hf
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [Lift, f, decide_eq_true_eq, Bool.and_eq_true]
  have hw := weight_bound g x y
  constructor
  · intro hwF
    exact ⟨⟨_, Nat.lt_succ_of_le hw⟩, sameClass_refl _, hwF⟩
  · rintro ⟨z, hz, hzF⟩
    exact (sameClass_sound F hc hw (Nat.le_of_lt_succ z.isLt) hz).trans hzF

private theorem freeResidue (g : X → Y → Bool) (hs : s = 1 ∨ s = 2)
    (hg : s = 2 → IsXorGadget g) (hW : 2 ≤ W) (z : ℕ) :
    RC p W 3 (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (gadgetWeight g x y % s = z % s)) := by
  rcases hs with rfl | rfl
  · convert (constant (p := p) (W := W) (d := 3) (A := Fin n → X) (B := Fin n → Y) true) using 1
    funext x y
    simp [Nat.mod_one]
  · exact parity g (hg rfl) hW z

end Upper

open Upper

/-- Non-modular synthesis with an arbitrary implementation of the two tails. -/
theorem rc_upper_tests {X Y : Type} (g : X → Y → Bool) (F : ℕ → Bool)
    {n u s W D : ℕ} (hs : s = 1 ∨ s = 2) (hg : s = 2 → IsXorGadget g)
    (hc : Central F n u s) (hw : n+u+2 ≤ W)
    (ht : ∀ k ≤ u, RC 0 W D (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (k ≤ gadgetWeight g x y)))
    (hz : ∀ k ≤ u, RC 0 W D (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (k ≤ n - gadgetWeight g x y))) :
    RC 0 W (D+8) (Lift g F n) := by
  refine assemble g F hc (by omega) (by omega) (by omega) ht hz ?_
  intro z
  exact up (freeResidue g hs hg (by omega) z) (by omega)


namespace Upper

variable {X Y : Type} [Fintype X] {n p W a q s : ℕ}

private theorem primePower (g : X → Y → Bool) (hp : p.Prime)
    (hx : Fintype.card X ≤ W) (hw : (n+p+2)^(p^a+1) ≤ W) (z : ℕ) :
    RC p W 6 (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (gadgetWeight g x y % p^a = z % p^a)) :=
  rc_modpow hp (fun i (x : Fin n → X) (y : Fin n → Y) => g (x i) (y i))
    (fun i => coordinate hx g i) hw z

/-- In characteristic two use one extra binary digit. For an odd prime
the free XOR parity supplies the coprime factor in the period. -/
private theorem residue (g : X → Y → Bool) (hs : s = 1 ∨ s = 2)
    (hg : s = 2 → IsXorGadget g)
    (hq : q = 1 ∨ (p.Prime ∧ ∃ a : ℕ, q = p^a))
    (hx : Fintype.card X ≤ W) (hW : 2 ≤ W)
    (hw : (n+p+2)^(2*q+1) ≤ W) (z : ℕ) :
    RC p W 7 (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (gadgetWeight g x y % (s*q) = z % (s*q))) := by
  rcases hq with rfl | ⟨hp, a, rfl⟩
  · rw [Nat.mul_one]
    exact up (freeResidue g hs hg hW z) (by decide)
  have hw' : (n+p+2)^(p^a+1) ≤ W :=
    (Nat.pow_le_pow_right (by omega : 0 < n+p+2) (by omega : p^a+1 ≤ 2*p^a+1)).trans hw
  rcases hs with rfl | rfl
  · rw [Nat.one_mul]
    exact RC.pad (primePower g hp hx hw' z)
  by_cases he : p = 2
  · subst p
    rw [← pow_succ'] at hw ⊢
    exact RC.pad (primePower g hp hx hw z)
  have hpar := up (parity (n := n) (p := p) g (hg rfl) hW z) (by decide : 3 ≤ 6)
  have h := both hW hpar (primePower g hp hx hw' z)
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hcop := ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm he)).pow_right a
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).symm

end Upper

/-- Finite positive direction for ordinary and prime-modular rectangle
circuits. Taking p = 0 and q = 1 excludes modular gates entirely. -/
theorem rc_upper {X Y : Type} [Fintype X] (g : X → Y → Bool) (F : ℕ → Bool)
    {n u s q p : ℕ} (hs : s = 1 ∨ s = 2) (hg : s = 2 → IsXorGadget g)
    (hq : q = 1 ∨ (p.Prime ∧ ∃ a : ℕ, q = p^a))
    (hc : Central F n u (s*q)) :
    RC p ((n + p + Fintype.card X + 2)^(u+2*q+2)) 24 (Lift g F n) := by
  let B := n + p + Fintype.card X + 2
  let W := B ^ (u+2*q+2)
  have hB : 2 ≤ B := by unfold B; omega
  have hBW : B ≤ W := Nat.le_self_pow (by omega : u+2*q+2 ≠ 0) B
  have hx : Fintype.card X ≤ W := (by unfold B; omega : Fintype.card X ≤ B).trans hBW
  have hn : n + 1 ≤ W := (by unfold B; omega : n + 1 ≤ B).trans hBW
  have hu : u+1 ≤ W := (Nat.lt_two_pow_self (n := u)).trans_le
    ((Nat.pow_le_pow_left hB u).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hw : (n+p+2)^(2*q+1) ≤ W :=
    (Nat.pow_le_pow_left (by unfold B; omega : n+p+2 ≤ B) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have ht : ∀ k ≤ u, n^k ≤ W := fun k hk =>
    (Nat.pow_le_pow_left (by unfold B; omega : n ≤ B) k).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hW := hB.trans hBW
  refine up (assemble (d := 7) (p := p) g F hc hn hu hW ?_ ?_ ?_) (by decide)
  · intro k hk
    exact threshold g hx (by omega) k (ht k hk)
  · intro k hk
    have h := threshold (p := p) (fun a b => !(g a b)) hx (by omega : n ≤ W) k (ht k hk)
    simp_rw [weight_neg g] at h
    exact h
  · intro z
    exact up (residue g hs hg hq hx hW hw z) (by decide)

end PHCC

end PartUpper


/-! ## Perfect -/
section PartPerfect

namespace PHCC

open Finset

open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A map having a collision at distinct x and y has one free value fewer.
Overwrite the value at y to encode an arbitrary color together with that map. -/
private theorem collision_count (Y : Type*) [Fintype Y] [DecidableEq Y] (x y : X) :
    Fintype.card Y * #{f : X → Y | x ≠ y ∧ f x = f y} ≤ Fintype.card (X → Y) := by
  let g : Y × {f : X → Y // x ≠ y ∧ f x = f y} → (X → Y) :=
    fun p => Function.update p.2.val y p.1
  have hg : Function.Injective g := by
    rintro ⟨a,⟨f,hxy,hf⟩⟩ ⟨b,⟨r,_,hr⟩⟩ h
    change Function.update f y a = Function.update r y b at h
    have heq (z : X) (hz : z ≠ y) : f z = r z := by
      simpa only [Function.update_of_ne hz] using congrFun h z
    apply Prod.ext
    · simpa using congrFun h y
    · apply Subtype.ext
      change f = r
      funext z
      by_cases hz : z = y
      · rw [hz, ← hf, ← hr, heq x hxy]
      · exact heq z hz
  simpa only [Fintype.card_prod, Fintype.card_subtype] using Fintype.card_le_of_injective g hg

/-- A union bound over ordered pairs in U shows at least half the maps
are injective there, provided the palette contains at least 2 |U|² colors. -/
private theorem many_injective (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (U : Finset X) (hu : 2 * U.card^2 ≤ Fintype.card Y) :
    2 * #{f : X → Y | ¬ Set.InjOn f ↑U} ≤ Fintype.card (X → Y) := by
  let C (p : X × X) := univ.filter fun f : X → Y => p.1 ≠ p.2 ∧ f p.1 = f p.2
  have hs : (univ.filter fun f : X → Y => ¬ Set.InjOn f ↑U) ⊆ (U ×ˢ U).biUnion C := by
    intro f hf
    have h := (mem_filter.mp hf).2
    by_contra hn
    apply h
    intro x hx y hy heq
    by_contra hxy
    exact hn (mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
      mem_filter.mpr ⟨mem_univ _, hxy, heq⟩⟩)
  have hb : Fintype.card Y * #{f : X → Y | ¬ Set.InjOn f ↑U}
      ≤ U.card^2 * Fintype.card (X → Y) := by
    refine (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
    rw [mul_sum]
    have h := sum_le_card_nsmul (U ×ˢ U) (fun p => Fintype.card Y * (C p).card)
      (Fintype.card (X → Y)) (fun p _ => collision_count Y p.1 p.2)
    simpa only [card_product, smul_eq_mul, sq] using h
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Y))
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left 2 hb).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hu

/-- A single map separates at least half of any given family of small sets. -/
private theorem halve_unseparated (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (A : Finset (Finset X)) (ha : ∀ U ∈ A, 2 * U.card^2 ≤ Fintype.card Y) :
    ∃ f : X → Y, 2 * #{U ∈ A | ¬ Set.InjOn f ↑(U : Finset X)} ≤ A.card := by
  have h : (∑ f : X → Y, 2 * #{U ∈ A | ¬ Set.InjOn f ↑(U : Finset X)})
      ≤ ∑ _f : X → Y, A.card := by
    simp only [card_filter]
    rw [← mul_sum, sum_comm, mul_sum]
    have hh := sum_le_card_nsmul A
      (fun U => 2 * #{f : X → Y | ¬ Set.InjOn f ↑(U : Finset X)}) (Fintype.card (X → Y))
      (fun U hU => many_injective Y U (ha U hU))
    simpa only [card_filter, sum_const, card_univ, smul_eq_mul, mul_comm] using hh
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨f,hf⟩

/-- Greedily halve the family of sets still needing an injective map. -/
private theorem separate_sets (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (k : ℕ) (A : Finset (Finset X)) (ha : ∀ U ∈ A, 2 * U.card^2 ≤ Fintype.card Y)
    (hk : A.card < 2^k) :
    ∃ h : Fin k → X → Y, ∀ U ∈ A, ∃ i, Set.InjOn (h i) ↑(U : Finset X) := by
  induction k generalizing A with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    intro U hU
    have := card_pos.mpr ⟨U,hU⟩
    rw [pow_zero] at hk
    omega
  | succ k ih =>
    obtain ⟨f,hf⟩ := halve_unseparated Y A ha
    let B := A.filter fun U => ¬ Set.InjOn f ↑(U : Finset X)
    have hB : B.card < 2^k := by
      rw [Nat.pow_succ'] at hk
      exact Nat.lt_of_mul_lt_mul_left (hf.trans_lt hk)
    obtain ⟨g,hg⟩ := ih B (fun U hU => ha U (mem_filter.mp hU).1) hB
    refine ⟨Fin.cons f g, ?_⟩
    intro U hU
    by_cases hu : Set.InjOn f ↑(U : Finset X)
    · exact ⟨0,by simpa using hu⟩
    · obtain ⟨i,hi⟩ := hg U (mem_filter.mpr ⟨hU,hu⟩)
      exact ⟨i.succ,by simpa using hi⟩

/-- A nonuniform perfect hash family of n+1 maps, each using 2t²+2 colors.
The same family works simultaneously for every set of at most t positions. -/
theorem perfect_hash (n t : ℕ) :
    ∃ h : Fin (n+1) → Fin n → Fin (2*t^2+2),
      ∀ U : Finset (Fin n), U.card ≤ t → ∃ i, Set.InjOn (h i) (↑U : Set (Fin n)) := by
  let A := univ.filter fun U : Finset (Fin n) => U.card ≤ t
  have ha : ∀ U ∈ A, 2 * U.card^2 ≤ Fintype.card (Fin (2*t^2+2)) := by
    intro U hU
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (mem_filter.mp hU).2 2)).trans
      (Nat.le_add_right _ _)
  have hk : A.card < 2^(n+1) := by
    refine (card_filter_le _ _).trans_lt ?_
    rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  obtain ⟨h,hh⟩ := separate_sets (Fin (2*t^2+2)) (n+1) A ha hk
  exact ⟨h, fun U hU => hh U (mem_filter.mpr ⟨mem_univ _,hU⟩)⟩

end PHCC

end PartPerfect


/-! ## SmallCount -/
section PartSmallCount

/-!
# Counting a polylogarithmic number of flags in fixed depth

A node guesses a tuple of lower bounds on the child counts whose sum reaches
the threshold. Each guess requires a single AND of child thresholds. A tree
of branching factor b = ⌊√(log₂ n)⌋ has enough leaves at constant height,
and the number of guesses at each node is eventually at most n.
-/
namespace PHCC

open Filter Finset

namespace SmallCount

variable {X Y : Type} {d W b m : ℕ}

private theorem anyOf {ι : Type} [Fintype ι] (hw : Fintype.card ι ≤ W)
    (f : ι → X → Y → Bool) (hf : ∀ i, RC 0 W d (f i)) :
    RC 0 W (d+3) (fun x y => decide (∃ i, f i x y = true)) := by
  have h := RC.neg (RC.conj hw (fun i x y => !(f i x y)) (fun i => RC.neg (hf i)))
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp

/-- Combine b children, each counting m bits, by a disjunction of conjunctions. -/
private theorem node (hb : b ≤ W) (hw : (m+1)^b ≤ W)
    (f : Fin b → Fin m → X → Y → Bool)
    (hf : ∀ i t, RC 0 W d (fun x y => decide (t ≤ ∑ j, (f i j x y).toNat)))
    (t : ℕ) :
    RC 0 W (d+4) (fun x y => decide (t ≤ ∑ i, ∑ j, (f i j x y).toNat)) := by
  let count (i : Fin b) (x : X) (y : Y) := ∑ j, (f i j x y).toNat
  let P (a : Fin b → Fin (m+1)) := t ≤ ∑ i, (a i).val
  let _ : DecidablePred P := fun a => Nat.decLe _ _
  have hP : Fintype.card {a // P a} ≤ W := by
    refine (Fintype.card_subtype_le P).trans ?_
    simpa only [Fintype.card_fun, Fintype.card_fin] using hw
  let G (a : {a // P a}) (x : X) (y : Y) :=
    decide (∀ i, decide ((a.val i).val ≤ count i x y) = true)
  have hG : ∀ a, RC 0 W (d+1) (G a) := by
    intro a
    have hc := RC.conj (by simpa using hb : Fintype.card (Fin b) ≤ W)
      (fun i x y => decide ((a.val i).val ≤ count i x y)) (fun i => hf i _)
    convert hc using 1
    funext x y
    simp [G]
  have h := anyOf hP G hG
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [G, decide_eq_true_eq]
  constructor
  · intro ht
    have hbound (i : Fin b) : count i x y < m+1 := by
      apply Nat.lt_succ_of_le
      unfold count
      refine (sum_le_sum fun j _ => Bool.toNat_le (f i j x y)).trans ?_
      simp
    exact ⟨⟨fun i => ⟨count i x y, hbound i⟩, ht⟩, fun _ => le_rfl⟩
  · rintro ⟨a, ha⟩
    exact le_trans (show t ≤ ∑ i, (a.val i).val from a.property)
      (sum_le_sum fun i _ => ha i)

/-- A full b-ary tree of height k needs four additional layers per level. -/
private theorem tree (k : ℕ) (hb : 0 < b) (hbW : b ≤ W) (hw : (b^k+1)^b ≤ W)
    (f : Fin (b^k) → X → Y → Bool) (hf : ∀ i, RC 0 W d (f i)) (t : ℕ) :
    RC 0 W (d+4*k) (fun x y => decide (t ≤ ∑ i, (f i x y).toNat)) := by
  induction k generalizing t with
  | zero =>
    revert f
    rw [Nat.pow_zero, Nat.mul_zero, Nat.add_zero]
    intro f hf
    simp only [Fin.sum_univ_one]
    match t with
    | 0 => simpa using (RC.rect (p := 0) (W := W) d (fun _ : X => true) (fun _ : Y => true))
    | 1 =>
      convert hf 0 using 1
      funext x y
      cases f 0 x y <;> rfl
    | u+2 =>
      convert (RC.rect (p := 0) (W := W) d (fun _ : X => false) (fun _ : Y => true)) using 1
      funext x y
      have h : ¬u + 2 ≤ (f 0 x y).toNat := by
        have := Bool.toNat_le (f 0 x y)
        omega
      simp [h]
  | succ k ih =>
    let e : (Fin b × Fin (b^k)) ≃ Fin (b^(k+1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ'])
    have hsmall : (b^k+1)^b ≤ W :=
      (Nat.pow_le_pow_left (Nat.add_le_add_right
        (Nat.pow_le_pow_right hb (Nat.le_succ k)) 1) b).trans hw
    have h := node hbW hsmall (fun i j => f (e (i,j)))
      (fun i => ih hsmall _ (fun j => hf (e (i,j)))) t
    rw [Nat.mul_succ, ← Nat.add_assoc]
    convert h using 1
    funext x y
    have he := e.sum_comp (fun i => (f i x y).toNat)
    rw [Fintype.sum_prod_type] at he
    simp only [he]

/-- Unused leaves compute the constant zero. -/
private theorem padded (k : ℕ) (hb : 0 < b) (hbW : b ≤ W) (hw : (b^k+1)^b ≤ W)
    (hm : m ≤ b^k) (f : Fin m → X → Y → Bool)
    (hf : ∀ i, RC 0 W d (f i)) (t : ℕ) :
    RC 0 W (d+4*k) (fun x y => decide (t ≤ ∑ i, (f i x y).toNat)) := by
  let g (i : Fin (b^k)) : X → Y → Bool :=
    if h : i.val < m then f ⟨i.val, h⟩ else fun _ _ => false
  have hg (i : Fin (b^k)) : RC 0 W d (g i) := by
    unfold g
    split
    · exact hf _
    · exact RC.rect d (fun _ => false) (fun _ => true)
  have h := tree k hb hbW hw g hg t
  convert h using 1
  funext x y
  have he : ∑ i, (f i x y).toNat = ∑ i, (g i x y).toNat := by
    refine Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm) _ _ ?_ ?_
    · intro i hi
      have hi' : ¬ i.val < m := fun hlt => hi ⟨⟨i.val, hlt⟩, rfl⟩
      simp [g, hi']
    · intro i
      simp [g]
  simp only [he]

/-- At height 4k the tree covers (log₂(n)+2)^k leaves. The enumeration
of all candidate child counts uses at most (2^b)^b ≤ n terms. -/
theorem branching (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, 0 < b ∧ b ≤ n ∧
      (Nat.log 2 n + 2)^k ≤ b^(4*k) ∧ (b^(4*k)+1)^b ≤ n := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (4*k) (by norm_num : (1:ℝ) < 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop (2^((N+2)*(N+2)) : ℕ)] with n hn
  let b := Nat.sqrt (Nat.log 2 n)
  have hb : N + 2 ≤ b := Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by decide) hn)
  have hpos : n ≠ 0 := by
    have : 0 < (2:ℕ)^((N+2)*(N+2)) := by positivity
    omega
  refine ⟨b, by omega, (Nat.sqrt_le_self _).trans (Nat.log_le_self _ _), ?_, ?_⟩
  · have hlog : Nat.log 2 n < (b+1)^2 := Nat.lt_succ_sqrt' _
    have hbb : b+2 ≤ b^2 := by nlinarith
    have hcap : Nat.log 2 n + 2 ≤ b^4 := by
      calc
        _ ≤ (b+2)^2 := by nlinarith
        _ ≤ (b^2)^2 := Nat.pow_le_pow_left hbb _
        _ = _ := by ring
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hcap k
  · have hs : (b:ℝ)^(4*k) < (2:ℝ)^b := by
      have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^b)).mp (hN b (by omega))
      simpa using ht
    have ht : b^(4*k) < (2:ℕ)^b := by exact_mod_cast hs
    calc
      _ ≤ (2^b)^b := Nat.pow_le_pow_left ht _
      _ = (2:ℕ)^(b*b) := (Nat.pow_mul _ _ _).symm
      _ ≤ (2:ℕ)^(Nat.log 2 n) := Nat.pow_le_pow_right (by decide) (Nat.sqrt_le _)
      _ ≤ n := Nat.pow_log_le_self 2 hpos

end SmallCount

/-- At any fixed polynomial in log(n) many inputs, every threshold can
be computed using fixed additional depth and fan-in at most n+2. -/
theorem small_count (m : ℕ → ℕ) (hm : PL m) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ {X Y : Type} {d W : ℕ}, n+2 ≤ W →
      ∀ (f : Fin (m n) → X → Y → Bool), (∀ i, RC 0 W d (f i)) →
      ∀ t : ℕ, RC 0 W (d+D) (fun x y => decide (t ≤ ∑ i, (f i x y).toNat)) := by
  obtain ⟨k, hk⟩ := hm
  refine ⟨4*(4*k), ?_⟩
  filter_upwards [hk, SmallCount.branching k] with n hn htree
  obtain ⟨b, hb, hbn, hcap, hw⟩ := htree
  intro X Y d W hW f hf t
  exact SmallCount.padded (4*k) hb (by omega) (by omega) (hn.trans hcap) f hf t

end PHCC

end PartSmallCount


/-! ## Polynomial -/
section PartPolynomial

/-!
# Polynomial-width upper bound for centrally periodic families

A perfect hash function preserves a witness of at most u one-bits in
distinct buckets. Counting occupied buckets never increases the weight,
so taking an OR over the family of hashes computes every threshold up to u.
Counting on the polylogarithmic bucket set costs only constant depth.
-/

namespace PHCC

open Finset Filter

namespace Polynomial

variable {X Y : Type} {n m u W D : ℕ}

/-- The bit for bucket b is the OR of the one-bits mapped to b. -/
private def bucket (g : X → Y → Bool) (h : Fin n → Fin m) (b : Fin m)
    (x : Fin n → X) (y : Fin n → Y) : Bool :=
  decide (∃ j, (decide (h j = b) && g (x j) (y j)) = true)

private theorem bucket_count (g : X → Y → Bool) (h : Fin n → Fin m)
    (x : Fin n → X) (y : Fin n → Y) :
    (∑ b, (bucket g h b x y).toNat) =
      #((univ.filter fun i => g (x i) (y i) = true).image h) := by
  have he : (univ.filter fun b => bucket g h b x y = true) =
      (univ.filter fun i => g (x i) (y i) = true).image h := by
    ext b
    simp [bucket, and_comm]
  rw [← he, card_filter]
  refine sum_congr rfl fun b _ => ?_
  cases bucket g h b x y <;> rfl

/-- A perfect hash family detects thresholds by the number of occupied buckets. -/
theorem threshold_image (h : Fin (n+1) → Fin n → Fin m)
    (hh : ∀ U : Finset (Fin n), U.card ≤ u → ∃ i, Set.InjOn (h i) (↑U : Set (Fin n)))
    (S : Finset (Fin n)) {t : ℕ} (ht : t ≤ u) :
    t ≤ S.card ↔ ∃ i, t ≤ (S.image (h i)).card := by
  constructor
  · intro hs
    obtain ⟨U, hsub, hcard⟩ := exists_subset_card_eq hs
    obtain ⟨i, hi⟩ := hh U (hcard.le.trans ht)
    exact ⟨i, hcard.ge.trans ((card_image_of_injOn hi).ge.trans
      (card_le_card (image_subset_image hsub)))⟩
  · rintro ⟨i, hi⟩
    exact hi.trans card_image_le

private theorem bucket_rc [Fintype X] (g : X → Y → Bool)
    (hx : Fintype.card X ≤ W) (hn : n ≤ W) (h : Fin n → Fin m) (b : Fin m) :
    RC 0 W 6 (bucket g h b) := by
  have hc := Upper.anyOf (p := 0) (by simpa using hn : Fintype.card (Fin n) ≤ W)
    (fun i (x : Fin n → X) (y : Fin n → Y) => decide (h i = b) && g (x i) (y i))
    (fun i => Upper.coordinate hx (fun a c => decide (h i = b) && g a c) i)
  convert hc using 1
  funext x y
  simp [bucket]

/-- For one hash, count occupied buckets. OR over all hashes to avoid
collisions on a threshold witness. -/
private theorem threshold [Fintype X] (g : X → Y → Bool)
    (hx : Fintype.card X ≤ W) (hn : n+1 ≤ W)
    (h : Fin (n+1) → Fin n → Fin m)
    (hh : ∀ U : Finset (Fin n), U.card ≤ u → ∃ i, Set.InjOn (h i) (↑U : Set (Fin n)))
    (count : ∀ (f : Fin m → (Fin n → X) → (Fin n → Y) → Bool),
      (∀ i, RC 0 W 6 (f i)) → ∀ t : ℕ, RC 0 W (6+D)
        (fun x y => decide (t ≤ ∑ i, (f i x y).toNat)))
    (t : ℕ) (ht : t ≤ u) :
    RC 0 W (6+D+3) (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (t ≤ gadgetWeight g x y)) := by
  have hc := Upper.anyOf (by simpa using hn : Fintype.card (Fin (n+1)) ≤ W)
    (fun i (x : Fin n → X) (y : Fin n → Y) =>
      decide (t ≤ ∑ b, (bucket g (h i) b x y).toNat))
    (fun i => count (bucket g (h i)) (bucket_rc g hx (by omega) (h i)) t)
  convert hc using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, bucket_count, Upper.weight_card]
  exact threshold_image h hh _ ht

end Polynomial

/-- Polylogarithmic tails and period one (or two for an XOR gadget)
yield a fixed-depth family. The bound on fan-in is linear. -/
theorem poly_upper_linear {X Y : Type} [Fintype X] (g : X → Y → Bool)
    (F : ℕ → ℕ → Bool) {s : ℕ} (hs : s = 1 ∨ s = 2)
    (hg : s = 2 → IsXorGadget g) (u : ℕ → ℕ) (hu : PL u)
    (hc : ∀ᶠ n in atTop, Central (F n) n (u n) s) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ W, 2*n+2 ≤ W → RC 0 W D (Lift g (F n) n) := by
  have hm : PL (fun n => 2 * (u n)^2 + 2) :=
    ((PL.const 2).mul (hu.pow 2)).add (PL.const 2)
  obtain ⟨D, hD⟩ := small_count _ hm
  refine ⟨6+D+3+8, ?_⟩
  filter_upwards [hc, hD, hu.small, eventually_ge_atTop (Fintype.card X)]
    with n hcen hcount hsmall hsize
  intro W hW
  obtain ⟨h, hh⟩ := perfect_hash n (u n)
  have hw : n + u n + 2 ≤ W := by omega
  have hx : Fintype.card X ≤ W := by omega
  have hn : n+1 ≤ W := by omega
  have count := hcount (X := Fin n → X) (Y := Fin n → Y) (d := 6)
    (W := W) (by omega)
  refine rc_upper_tests g (F n) hs hg hcen hw
    (Polynomial.threshold g hx hn h hh count) ?_
  intro k hk
  have ht := Polynomial.threshold (fun a b => !(g a b)) hx hn h hh count k hk
  simp_rw [Upper.weight_neg g] at ht
  exact ht

/-- The polynomial-fan-in formulation of the same construction. -/
theorem poly_upper {X Y : Type} [Fintype X] (g : X → Y → Bool)
    (F : ℕ → ℕ → Bool) {s : ℕ} (hs : s = 1 ∨ s = 2)
    (hg : s = 2 → IsXorGadget g) (u : ℕ → ℕ) (hu : PL u)
    (hc : ∀ᶠ n in atTop, Central (F n) n (u n) s) :
    ∃ D C : ℕ, ∀ᶠ n in atTop, RC 0 ((n+2)^C) D (Lift g (F n) n) := by
  obtain ⟨D, hD⟩ := poly_upper_linear g F hs hg u hu hc
  refine ⟨D, 2, ?_⟩
  filter_upwards [hD] with n hn
  exact hn _ (by nlinarith)

end PHCC

end PartPolynomial


/-! ## Space -/
section PartSpace

/-!
# Logarithmic depth for symmetric lifts

Split the coordinates into two blocks. Guess the weight j in the first block,
verify this guess, and compute the shifted profile F(j + ·) in the other block.
-/

namespace PHCC
open Filter Finset

private def blockWeight {X Y : Type} {n : ℕ} (g : X → Y → Bool)
    (S : Finset (Fin n)) (x : Fin n → X) (y : Fin n → Y) : ℕ :=
  ∑ i ∈ S, (g (x i) (y i)).toNat

private theorem blockSpace {X Y : Type} [Fintype X] {n W : ℕ}
    (g : X → Y → Bool) (hX : Fintype.card X ≤ W) (hn : n+1 ≤ W) (hw : 2 ≤ W)
    (k : ℕ) (S : Finset (Fin n)) (hS : #S ≤ 2^k) (F : ℕ → Bool) :
    RC 0 W (3+4*k) (fun x y => F (blockWeight g S x y)) := by
  induction k generalizing S F with
  | zero =>
    rw [pow_zero] at hS
    by_cases h : #S = 0
    · rw [card_eq_zero.mp h]
      simpa [blockWeight] using
        (Upper.constant (p:=0) (W:=W) (d:=3) (A:=Fin n → X) (B:=Fin n → Y) (F 0))
    · obtain ⟨i,rfl⟩ := card_eq_one.mp (show #S = 1 by omega)
      simpa [blockWeight] using Upper.localMessage (p := 0) hX (fun x : Fin n → X => x i)
        (fun a (y : Fin n → Y) => F (g a (y i)).toNat)
  | succ k ih =>
    rw [pow_succ] at hS
    obtain ⟨B,hB,hcard⟩ := exists_subset_card_eq (min_le_right (2^k) #S)
    let A := S \ B
    have ha : #A ≤ 2^k := by
      rw [show A = S \ B from rfl,card_sdiff_of_subset hB,hcard]
      omega
    have hb : #B ≤ 2^k := hcard.trans_le (min_le_left _ _)
    let part (j : Fin (n+1)) (x : Fin n → X) (y : Fin n → Y) :=
      decide (blockWeight g A x y = j.val) && F (j.val + blockWeight g B x y)
    have hpart (j : Fin (n+1)) : RC 0 W (3+4*k+1) (part j) :=
      Upper.both hw (ih A ha (fun t => decide (t = j.val))) (ih B hb (fun t => F (j.val+t)))
    have h := Upper.anyOf (by simpa using hn : Fintype.card (Fin (n+1)) ≤ W) part hpart
    rw [show 3+4*(k+1) = 3+4*k+1+3 by omega]
    convert h using 1
    funext x y
    have hadd : blockWeight g A x y + blockWeight g B x y = blockWeight g S x y :=
      sum_sdiff hB
    have hbound : blockWeight g A x y ≤ n := by
      unfold blockWeight
      calc
        _ ≤ ∑ _ ∈ A, 1 := sum_le_sum (fun i _ => by cases g (x i) (y i) <;> decide)
        _ = #A := by simp
        _ ≤ n := by simpa using card_le_univ A
    apply Bool.eq_iff_iff.mpr
    simp only [part,decide_eq_true_eq,Bool.and_eq_true]
    constructor
    · intro hx
      exact ⟨⟨_,Nat.lt_succ_of_le hbound⟩, rfl, hadd.symm ▸ hx⟩
    · rintro ⟨j,hj,hf⟩
      rw [← hadd,hj]
      exact hf

/-- Arbitrary symmetric lifts have logarithmic depth and polynomial fan-in. -/
theorem space_upper {X Y : Type} [Fintype X] (g : X → Y → Bool) (F : ℕ → ℕ → Bool) :
    ∃ d b : ℕ → ℕ, PL d ∧ PL b ∧
      ∀ᶠ n in atTop, RC 0 (2^(b n)) (d n) (Lift g (F n) n) := by
  refine ⟨_, _, (PL.const 3).add ((PL.const 4).mul PL.base), PL.base, ?_⟩
  filter_upwards [eventually_ge_atTop (Fintype.card X + 2)] with n hn
  have hpow : n < 2^(Nat.log 2 n + 2) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact blockSpace (W := 2^(Nat.log 2 n + 2)) g (by omega) (by omega) (by omega)
    (Nat.log 2 n + 2) (univ : Finset (Fin n)) (by simpa using hpow.le) (F n)

end PHCC

end PartSpace


/-! ## Sensitivity -/
section PartSensitivity

/-!
# The sensitivity criterion for a short central period

For a profile with no jumps in the middle, bound every binomial coefficient
that occurs in the sensitivity sum by a power of the input length. Conversely,
a single jump at distance at least u from both ends contributes at least 4^u
to the sensitivity after multiplying by 2^n.
-/

namespace PHCC

open Filter Finset

namespace Influence

variable {F : ℕ → Bool} {s n u : ℕ}

/-- Only the first and last u layers can contribute to the sum. -/
private theorem layers_of_central (hn : s ≤ n) (h : Central F n u s) :
    layerSum F n s ≤ (n+2)^(u+1) := by
  have hterm (j : ℕ) (hj : j ∈ jumps F n s) : (n-s).choose j ≤ (n+2)^u := by
    obtain ⟨hj, hne⟩ := mem_filter.mp hj
    have hj' : j ≤ n-s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsmall (k : ℕ) (hk : k ≤ u) : (n-s).choose k ≤ (n+2)^u :=
      (Nat.choose_le_pow (n-s) k).trans
        ((Nat.pow_le_pow_left (show n-s ≤ n+2 by omega) k).trans
          (Nat.pow_le_pow_right (by omega) hk))
    by_cases hju : j < u
    · exact hsmall j hju.le
    · have hright : ¬ j + s + u ≤ n := fun hjn => hne (h j (by omega) hjn)
      rw [← Nat.choose_symm hj']
      exact hsmall _ (by omega)
  have hcard : #(jumps F n s) ≤ n+2 := by
    unfold jumps
    exact (card_filter_le _ _).trans (by rw [card_range]; omega)
  unfold layerSum
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [smul_eq_mul, Nat.pow_succ']
  exact Nat.mul_le_mul_right _ hcard

/-- A central period bounds the scaled sensitivity uniformly in the profile. -/
theorem sensitivity_bound_of_central (hs : s = 1 ∨ s = 2) (hn : s ≤ n)
    (h : Central F n u s) :
    (2:ℚ)^n * sensitivity F n s ≤ ((n:ℚ)+2)^(u+3) := by
  have hnat : 2*n*layerSum F n s ≤ (n+2)^(u+3) := by
    calc
      _ ≤ (n+2)^2 * (n+2)^(u+1) :=
        Nat.mul_le_mul (by nlinarith) (layers_of_central hn h)
      _ = _ := by rw [← Nat.pow_add, show 2 + (u+1) = u+3 by omega]
  rw [sensitivity_eq F hs hn]
  exact_mod_cast hnat

/-- A jump with at least u layers on either side witnesses a large
binomial coefficient in the sensitivity sum. -/
theorem central_of_sensitivity_bound (hs : s = 1 ∨ s = 2) (hn : s ≤ n) (hu : 0 < u)
    (h : (2:ℚ)^n * sensitivity F n s < (4:ℚ)^u) :
    Central F n u s := by
  intro j hj hj'
  by_contra hne
  have hmem : j ∈ jumps F n s := mem_filter.mpr ⟨mem_range.mpr (by omega), hne⟩
  have hsum : u.centralBinom ≤ layerSum F n s := by
    calc
      _ ≤ (u+j).choose u := Nat.choose_le_choose u (by omega : 2*u ≤ u+j)
      _ = (u+j).choose j := Nat.choose_symm_add
      _ ≤ (n-s).choose j := Nat.choose_le_choose j (by omega)
      _ ≤ _ := single_le_sum (f := fun i => (n-s).choose i)
        (fun _ _ => Nat.zero_le _) hmem
  have hnat : 4^u ≤ 2*n*layerSum F n s :=
    (Nat.four_pow_le_two_mul_self_mul_centralBinom u hu).trans
      (Nat.mul_le_mul (by omega) hsum)
  rw [sensitivity_eq F hs hn] at h
  apply h.not_ge
  exact_mod_cast hnat

end Influence

/-- The scaled sensitivity is quasipolynomial exactly when the profile
is s-periodic outside polylogarithmically many layers at either end. -/
theorem shortPeriod_iff_sensitivity (F : ℕ → ℕ → Bool) {s : ℕ} (hs : s = 1 ∨ s = 2) :
    ShortPeriod F s ↔ ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop,
      (2:ℚ)^n * Influence.sensitivity (F n) n s ≤ (2:ℚ)^(b n) := by
  constructor
  · rintro ⟨u, hu, hcentral⟩
    obtain ⟨b, hb, hexp⟩ := (hu.add (PL.const 3)).exponential 0
    refine ⟨b, hb, ?_⟩
    filter_upwards [hcentral, hexp, eventually_ge_atTop s] with n hc he hn
    refine (Influence.sensitivity_bound_of_central hs hn hc).trans ?_
    exact_mod_cast he
  · rintro ⟨b, hb, hbound⟩
    refine ⟨_, hb.add (PL.const 1), ?_⟩
    filter_upwards [hbound, eventually_ge_atTop s] with n h hn
    refine Influence.central_of_sensitivity_bound hs hn (Nat.succ_pos _) (h.trans_lt ?_)
    have hpow : (2:ℕ)^(b n) < 4^(b n + 1) :=
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (b n))).trans_le
        (Nat.pow_le_pow_left (by decide) _)
    exact_mod_cast hpow

end PHCC

end PartSensitivity


/-! ## AndGate -/
section PartAndGate

namespace PHCC

theorem and_dep : DependsOnBoth Bool.and :=
  ⟨⟨false,true,true,by decide⟩,⟨true,false,true,by decide⟩⟩

theorem and_type : 1 = 2 ↔ IsXorGadget Bool.and := by
  constructor
  · intro h; omega
  · intro h
    have e := (xor_iff_even_subtables Bool.and and_dep).mp h false true false true
    exact absurd e (by decide)

end PHCC

end PartAndGate


/-! ## Classification -/
section PartClassification

/-!
# Classification of symmetric lifts
Geometry is an explicit hypothesis throughout the lower bounds.
The upper bounds use no geometric input.
-/
namespace PHCC
open Filter
variable {X Y : Type} [Fintype X] {g : X → Y → Bool} {s p : ℕ}

theorem modular_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) : QRect p g F ↔ PrimePeriod F s p := by
  refine ⟨mod_necessary hg hs hx hp geo, ?_⟩
  rintro ⟨u,a,hu,ha,hc⟩
  obtain ⟨b,hb,hw⟩ := ((hu.add ((PL.const 2).mul ha)).add (PL.const 2)).exponential
    (p+Fintype.card X)
  refine ⟨24,b,hb,?_⟩
  filter_upwards [hw,hc] with n h1 h2
  apply (rc_upper g (F n) (p:=p) hs hx.mp (.inr ⟨hp,a n,rfl⟩) h2).widen
  simpa only [Nat.add_assoc] using h1

theorem ph_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) : QRect 0 g F ↔ ShortPeriod F s := by
  refine ⟨ph_necessary hg hs hx geo2 geo3, ?_⟩
  rintro ⟨u,hu,hc⟩
  exact poly_to_q (poly_upper g F hs hx.mp u hu hc)

theorem polynomial_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) : PolyRect 0 g F ↔ ShortPeriod F s := by
  refine ⟨fun h => ph_necessary hg hs hx geo2 geo3 (poly_to_q h), ?_⟩
  rintro ⟨u,hu,hc⟩
  exact poly_upper g F hs hx.mp u hu hc

theorem sensitivity_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    QRect 0 g F ↔ ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop,
      (2:ℚ)^n * Influence.sensitivity (F n) n s ≤ (2:ℚ)^(b n) :=
  (ph_classification hg hs hx geo2 geo3 F).trans (shortPeriod_iff_sensitivity F hs)

abbrev Language := (n : ℕ) → Bits n → Bits n → Bool

def PHcc : Set Language := { L | ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧
  ∀ᶠ n in atTop, RC 0 (2^(b n)) d (L n) }

def PSPACEcc : Set Language := { L | ∃ d b : ℕ → ℕ, PL d ∧ PL b ∧
  ∀ᶠ n in atTop, RC 0 (2^(b n)) (d n) (L n) }

def intersection (F : ℕ → ℕ → Bool) : Language := fun n => Lift Bool.and (F n) n

theorem intersection_iff (geo2 : Geometry 2) (geo3 : Geometry 3) (F : ℕ → ℕ → Bool) :
    intersection F ∈ PHcc ↔ ShortPeriod F 1 :=
  ph_classification and_dep (.inl rfl) and_type geo2 geo3 F

theorem central_change (geo2 : Geometry 2) (geo3 : Geometry 3) (F : ℕ → ℕ → Bool)
    (hjump : ∀ n, 6 ≤ n → ∃ j, j+1 ≥ n/2 ∧ j ≤ n/2 ∧ F n j ≠ F n (j+1)) :
    intersection F ∈ PSPACEcc \ PHcc := by
  refine ⟨space_upper Bool.and F, ?_⟩
  intro h
  obtain ⟨u,hu,hc⟩ := (intersection_iff geo2 geo3 F).mp h
  obtain ⟨n,hn,hu',h⟩ :=
    ((eventually_ge_atTop 6).and ((((PL.const 4).mul hu).small).and hc)).exists
  obtain ⟨j,hj,hj',hne⟩ := hjump n hn
  exact hne (h j (by omega) (by omega))

def IP : Language := intersection (fun _ j => decide (j%2 = 1))
def Majority : Language := intersection (fun n j => decide ((n+1)/2 ≤ j))
def Middle : Language := intersection (fun n j => decide (j = n/2))

theorem inner_product (geo2 : Geometry 2) (geo3 : Geometry 3) : IP ∈ PSPACEcc \ PHcc := by
  apply central_change geo2 geo3
  intro n hn
  refine ⟨n/2, by omega, le_rfl, ?_⟩
  simp; omega

theorem majority (geo2 : Geometry 2) (geo3 : Geometry 3) : Majority ∈ PSPACEcc \ PHcc := by
  apply central_change geo2 geo3
  intro n hn
  refine ⟨(n+1)/2-1,by omega,by omega,?_⟩
  simp; omega

theorem middle (geo2 : Geometry 2) (geo3 : Geometry 3) : Middle ∈ PSPACEcc \ PHcc := by
  apply central_change geo2 geo3
  intro n hn
  refine ⟨n/2,by omega,le_rfl,?_⟩
  simp

theorem strict_separation (geo2 : Geometry 2) (geo3 : Geometry 3) : PHcc ⊂ PSPACEcc := by
  constructor
  · rintro L ⟨d,b,hb,hc⟩
    exact ⟨_,b,PL.const d,hb,hc⟩
  · intro h
    exact (inner_product geo2 geo3).2 (h (inner_product geo2 geo3).1)

end PHCC

end PartClassification


/-! ## Interleave -/
section PartInterleave

/-!
# Interleaving the residue classes of a symmetric profile

A part is indexed by the ambient input length n, but has its own number
of bits. Thus the two parity classes can have different lengths.
-/

namespace PHCC

open Filter

/-- The profile in residue class r modulo s, indexed by ambient length n. -/
def partProfile (F : ℕ → ℕ → Bool) (s r : ℕ) (n w : ℕ) := F n (r+s*w)

/-- Last weight index in the residue class, for n ≥ r. -/
def partLength (s r n : ℕ) := (n-r)/s

/-- The prime-power period condition for profiles of varying lengths N(n). -/
def AtPeriod (N : ℕ → ℕ) (F : ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  ∃ u a : ℕ → ℕ, PL u ∧ PL (fun n => p^(a n)) ∧
    ∀ᶠ n in atTop, Central (F n) (N n) (u n) (p^(a n))

/-- Every multiple of a central period works on the same interval. -/
private theorem central_multiple {F : ℕ → Bool} {n u q Q : ℕ}
    (hc : Central F n u q) (hd : q ∣ Q) : Central F n u Q := by
  obtain ⟨k, rfl⟩ := hd
  intro j hj hj'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hj' ⊢
    exact (ih (by omega)).trans (hc _ (by omega) hj')

/-- A common period for even and odd weights gives twice that period
for the original word. The division by two rounds down in each part. -/
private theorem join_parity {F : ℕ → ℕ → Bool} {n u v q : ℕ}
    (he : Central (partProfile F 2 0 n) (partLength 2 0 n) u q)
    (ho : Central (partProfile F 2 1 n) (partLength 2 1 n) v q) :
    Central (F n) n (2*(u+v)) (2*q) := by
  intro j hj hj'
  unfold partLength at he ho
  by_cases h : j % 2 = 0
  · have e := he (j/2) (by omega) (by omega)
    unfold partProfile at e
    rwa [show 0 + 2*(j/2) = j by omega, show 0 + 2*(j/2+q) = j + 2*q by omega] at e
  · have o := ho (j/2) (by omega) (by omega)
    unfold partProfile at o
    rwa [show 1 + 2*(j/2) = j by omega, show 1 + 2*(j/2+q) = j + 2*q by omega] at o

/-- A central period s times a polylogarithmic power of p is equivalent
to a polylogarithmic p-power period in each residue class modulo s. -/
theorem interleave {s p : ℕ} (hs : s = 1 ∨ s = 2) (hp : p.Prime)
    (F : ℕ → ℕ → Bool) :
    PrimePeriod F s p ↔ ∀ r < s, AtPeriod (partLength s r) (partProfile F s r) p := by
  constructor
  · rintro ⟨u, a, hu, ha, h⟩ r _
    refine ⟨u, a, hu, ha, ?_⟩
    filter_upwards [h, eventually_ge_atTop r] with n hn hr
    intro j hj hj'
    unfold partLength at hj'
    unfold partProfile
    rw [Nat.mul_add, ← Nat.add_assoc]
    apply hn <;> rcases hs with rfl | rfl <;> omega
  · intro h
    rcases hs with rfl | rfl
    · have hF : partProfile F 1 0 = F := by funext n w; simp [partProfile]
      simpa [AtPeriod, PrimePeriod, hF, partLength] using h 0 (by decide)
    obtain ⟨u, a, hu, ha, he⟩ := h 0 (by decide)
    obtain ⟨v, b, hv, hb, ho⟩ := h 1 (by decide)
    let A (n : ℕ) := max (a n) (b n)
    have hA : PL (fun n => p^(A n)) := by
      apply (ha.mul hb).mono
      apply Eventually.of_forall
      intro n
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right hp.pos (max_le (by omega) (by omega))
    refine ⟨_, A, (PL.const 2).mul (hu.add hv), hA, ?_⟩
    filter_upwards [he, ho] with n he' ho'
    exact join_parity
      (central_multiple he' (Nat.pow_dvd_pow p (le_max_left _ _)))
      (central_multiple ho' (Nat.pow_dvd_pow p (le_max_right _ _)))

end PHCC

end PartInterleave


/-! ## Degree -/
section PartDegree

namespace PHCC

open Filter

/-- Functions on the Boolean cube representable by polynomials of degree
at most d. Variables are the usual zero-one embeddings into K. -/
inductive Deg {n : ℕ} {K : Type} [CommRing K] : ℕ → (Bits n → K) → Prop
  | const (c : K) : Deg 0 (fun _ => c)
  | var (i : Fin n) : Deg 1 (fun x => ((x i).toNat : K))
  | add {d : ℕ} {f g : Bits n → K} : Deg d f → Deg d g → Deg d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : Bits n → K} :
      Deg d f → Deg e g → Deg (d+e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : Bits n → K} : d ≤ e → Deg d f → Deg e f

/-- A uniform random seed gives pointwise error at most a third at each
sufficiently large input length. -/
def PLDegree (p : ℕ) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ d : ℕ → ℕ, PL d ∧ ∀ᶠ n in atTop,
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, Deg (d n) (P w)) ∧
      ∀ z, 3 * (∑ w, if P w z = ((F n (∑ i, (z i).toNat)).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω

end PHCC

end PartDegree


/-! ## Boost -/
section PartBoost

namespace PHCC

open Finset

variable {Z K Ω : Type} [Field K] [DecidableEq K] [Fintype Ω] [Nonempty Ω]

/-- Multilinear majority agrees with a common Boolean value even if
the third input is an arbitrary field element. -/
def maj3 (x y z : K) : K := x*y + x*z + y*z - 2*x*y*z

def mismatch (b : Bool) (x : K) : ℕ :=
  if x = (b.toNat : K) then 0 else 1

private theorem maj3_bound (b : Bool) (x y z : K) :
    mismatch b (maj3 x y z) + 2 * mismatch b x * mismatch b y * mismatch b z ≤
      mismatch b x * mismatch b y + mismatch b x * mismatch b z + mismatch b y * mismatch b z := by
  have hxy (t : K) : maj3 (b.toNat:K) (b.toNat:K) t = b.toNat := by
    cases b <;> simp [maj3]; ring
  have hxz : maj3 (b.toNat:K) y (b.toNat:K) = b.toNat := by
    cases b <;> simp [maj3]; ring
  have hyz : maj3 x (b.toNat:K) (b.toNat:K) = b.toNat := by
    cases b <;> simp [maj3]; ring
  unfold mismatch
  by_cases hx : x = (b.toNat:K) <;> by_cases hy : y = (b.toNat:K) <;>
    by_cases hz : z = (b.toNat:K) <;> simp [hx,hy,hz,hxy,hxz,hyz] <;>
    split <;> decide

def triple (P : Ω → Z → K) (w : Ω × Ω × Ω) (z : Z) : K :=
  maj3 (P w.1 z) (P w.2.1 z) (P w.2.2 z)

def errors (P : Ω → Z → K) (f : Z → Bool) (z : Z) : ℕ :=
  ∑ w, mismatch (f z) (P w z)

omit [Nonempty Ω] in
private theorem triple_errors (P : Ω → Z → K) (f : Z → Bool) (z : Z) :
    errors (triple P) f z + 2 * (errors P f z)^3 ≤
      3 * (errors P f z)^2 * Fintype.card Ω := by
  have h := sum_le_sum (s := univ) fun w : Ω × Ω × Ω => fun _ =>
    maj3_bound (f z) (P w.1 z) (P w.2.1 z) (P w.2.2 z)
  simp only [Fintype.sum_prod_type, sum_add_distrib, ← mul_sum, ← sum_mul,
    sum_const, card_univ, smul_eq_mul] at h
  unfold errors triple
  simp only [Fintype.sum_prod_type]
  linarith only [h]

private theorem contract {b n c r s : ℕ} (h : c + 2*b^3 ≤ 3*b^2*n)
    (he : r*b ≤ s*n) (hr : 3*s ≤ r) (hp : 0 < r) :
    (9*r)*c ≤ (7*s)*(n*(n*n)) := by
  have hb : 3*b ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      r * (3*b) = 3*(r*b) := by ring
      _ ≤ 3*(s*n) := Nat.mul_le_mul_left _ he
      _ = (3*s)*n := by ring
      _ ≤ r*n := Nat.mul_le_mul_right _ hr
  have h' : 9*c ≤ 7*b*n^2 := by
    zify at h hb ⊢
    have h₁ : 0 ≤ (n:ℤ) - 3*b := by linarith
    have h₂ : 0 ≤ 7*(n:ℤ) - 6*b := by linarith
    nlinarith only [h, mul_nonneg (Int.natCast_nonneg b) (mul_nonneg h₁ h₂)]
  calc
    9*r*c = r*(9*c) := by ring
    _ ≤ r*(7*b*n^2) := Nat.mul_le_mul_left _ h'
    _ = 7*n^2*(r*b) := by ring
    _ ≤ 7*n^2*(s*n) := Nat.mul_le_mul_left _ he
    _ = 7*s*(n*(n*n)) := by ring


omit [Nonempty Ω] in
private theorem warmup (P : Ω → Z → K) (f : Z → Bool) (z : Z)
    (he : 3 * errors P f z ≤ Fintype.card Ω) :
    3 * 2 * errors (triple (triple (triple P))) f z ≤
      Fintype.card ((Ω × Ω × Ω) × (Ω × Ω × Ω) × (Ω × Ω × Ω)) ^ 3 := by
  have h₁ := contract (r := 3) (s := 1) (triple_errors P f z)
    (by simpa using he) (by decide) (by decide)
  have h₂ := contract (r := 27) (s := 7) (triple_errors (triple P) f z)
    (by simpa only [Fintype.card_prod] using h₁) (by decide) (by decide)
  have h₃ := contract (r := 243) (s := 49) (triple_errors (triple (triple P)) f z)
    (by simpa only [Fintype.card_prod] using h₂) (by decide) (by decide)
  rw [pow_succ', sq]
  omega


omit [Nonempty Ω] in
theorem double_accuracy (P : Ω → Z → K) (f : Z → Bool) (z : Z) (k : ℕ)
    (he : 3 * 2^k * errors P f z ≤ Fintype.card Ω) :
    3 * 2^(k+k) * errors (triple P) f z ≤ Fintype.card (Ω × Ω × Ω) := by
  have h := (Nat.le_add_right _ _).trans (triple_errors P f z)
  rw [Fintype.card_prod, Fintype.card_prod]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [pow_add]
  have h' := Nat.mul_le_mul_right (Fintype.card Ω) (Nat.pow_le_pow_left he 2)
  linarith only [h']

private theorem iter_boost
    (Good : ℕ → (Z → K) → Prop)
    (maj : ∀ {d P Q R}, Good d P → Good d Q → Good d R →
      Good (3*d) (fun z => maj3 (P z) (Q z) (R z)))
    (f : Z → Bool) (d t : ℕ) (P : Ω → Z → K) (hG : ∀ w, Good d (P w))
    (he : ∀ z, 3 * errors P f z ≤ Fintype.card Ω) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (Q : Ω' → Z → K),
      (∀ w, Good (3^t*(27*d)) (Q w)) ∧
        ∀ z, 3 * 2^(2^t) * errors Q f z ≤ Fintype.card Ω' := by
  induction t with
  | zero =>
    refine ⟨_,inferInstance,inferInstance,triple (triple (triple P)),?_,?_⟩
    · intro w
      rw [pow_zero,one_mul,show 27*d = 3*(3*(3*d)) by ring]
      have h₁ : ∀ w, Good (3*d) (triple P w) := fun _ => maj (hG _) (hG _) (hG _)
      have h₂ : ∀ w, Good (3*(3*d)) (triple (triple P) w) :=
        fun _ => maj (h₁ _) (h₁ _) (h₁ _)
      exact maj (h₂ _) (h₂ _) (h₂ _)
    · intro z
      rw [pow_zero, pow_one, Fintype.card_prod, Fintype.card_prod _ _]
      simpa only [Fintype.card_prod, pow_succ', pow_zero, one_mul, mul_one] using warmup P f z (he z)
  | succ t ih =>
    obtain ⟨Ω',hF,hN,Q,hQ,hE⟩ := ih
    refine ⟨_,inferInstance,inferInstance,triple Q,?_,?_⟩
    · intro w
      rw [pow_succ',mul_assoc]
      exact maj (hQ _) (hQ _) (hQ _)
    · intro z
      rw [pow_succ, mul_two]
      exact double_accuracy Q f z _ (hE z)

/-- Independent ternary majority amplifies pointwise success for an arbitrary
degree-like property. Three initial rounds bring the error below 1/6. Each
subsequent round doubles the number of bits of accuracy while tripling cost. -/
theorem boost
    (Good : ℕ → (Z → K) → Prop)
    (mono : ∀ {a b P}, a ≤ b → Good a P → Good b P)
    (maj : ∀ {d P Q R}, Good d P → Good d Q → Good d R →
      Good (3*d) (fun z => maj3 (P z) (Q z) (R z)))
    (f : Z → Bool) (d k : ℕ) (P : Ω → Z → K) (hG : ∀ w, Good d (P w))
    (he : ∀ z, 3 * (∑ w, if P w z = ((f z).toNat : K) then 0 else 1) ≤ Fintype.card Ω) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (Q : Ω' → Z → K),
      (∀ w, Good (108*(k+1)^2*d) (Q w)) ∧
      ∀ z, 2^k * (∑ w, if Q w z = ((f z).toNat : K) then 0 else 1) ≤ Fintype.card Ω' := by
  let t := (Nat.log 2 (k+1)).succ
  obtain ⟨Ω',hF,hN,Q,hQ,hE⟩ := iter_boost Good maj f d t P hG he
  refine ⟨Ω',hF,hN,Q,?_,?_⟩
  · intro w
    refine mono ?_ (hQ w)
    have h : 2^t ≤ 2*(k+1) := by
      rw [show t = (Nat.log 2 (k+1)).succ from rfl, Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero k))
    have h' : 3^t ≤ (2*(k+1))^2 := by
      refine (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) t).trans ?_
      rw [← pow_mul, mul_comm 2 t, pow_mul]
      exact Nat.pow_le_pow_left h 2
    refine (Nat.mul_le_mul_right (27*d) h').trans ?_
    exact le_of_eq (by ring)
  · intro z
    have h : k < 2^t := Nat.lt_trans (Nat.lt_succ_self k)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1))
    refine (Nat.mul_le_mul_right _ ?_).trans (hE z)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h.le).trans
      (Nat.le_mul_of_pos_left _ (by decide))

/-- Fix a single amplified sample for any finite list of inputs, allowing
repetitions in the list. -/
theorem boost_fix
    (Good : ℕ → (Z → K) → Prop)
    (mono : ∀ {a b P}, a ≤ b → Good a P → Good b P)
    (maj : ∀ {d P Q R}, Good d P → Good d Q → Good d R →
      Good (3*d) (fun z => maj3 (P z) (Q z) (R z)))
    (f : Z → Bool) (d k : ℕ) (P : Ω → Z → K) (hG : ∀ w, Good d (P w))
    (he : ∀ z, 3 * (∑ w, if P w z = ((f z).toNat : K) then 0 else 1) ≤ Fintype.card Ω)
    {I : Type} [Fintype I] (r : I → Z) :
    ∃ Q, Good (108*(k+1)^2*d) Q ∧
      2^k * (∑ i, if Q (r i) = ((f (r i)).toNat : K) then 0 else 1) ≤ Fintype.card I := by
  obtain ⟨Ω',hF,hN,Q,hQ,hE⟩ := boost Good mono maj f d k P hG he
  have h : (∑ w, 2^k * (∑ i, if Q w (r i) = ((f (r i)).toNat : K) then 0 else 1))
      ≤ ∑ _w : Ω', Fintype.card I := by
    rw [← mul_sum, sum_comm, mul_sum]
    have hh := sum_le_sum (s := univ) (fun i _ => hE (r i))
    simpa only [sum_const,card_univ,smul_eq_mul,mul_comm] using hh
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨Q w,hQ w,hw⟩

end PHCC

end PartBoost


/-! ## DegreeSim -/
section PartDegreeSim

/-!
# From probabilistic degree to approximation rank

A word in d variable names, allowing a blank in every slot, encodes a
monomial of degree at most d. This representation is redundant but keeps
the bound on dimension elementary, and multiplication is concatenation.
-/
namespace PHCC
open Submodule

section Columns
variable {n d e : ℕ} {K R : Type} [Field K] [CommRing R]

private def wordEval (K : Type) [Field K] (w : Fin d → Option (Fin n))
    (x : Bits n) : K :=
  ∏ j, (w j).elim 1 (fun i => ((x i).toNat : K))

private noncomputable def wordSpace (K : Type) [Field K] (n d : ℕ) :
    Submodule K (Bits n → K) :=
  span K (Set.range (wordEval (d:=d) (n:=n) K))

private theorem one_in_words : (1 : Bits n → K) ∈ wordSpace K n d := by
  apply subset_span
  refine ⟨fun _ : Fin d => none,?_⟩
  funext x
  simp [wordEval]

private theorem mul_in_words {P Q : Bits n → K} (hP : P ∈ wordSpace K n d)
    (hQ : Q ∈ wordSpace K n e) : P * Q ∈ wordSpace K n (d+e) := by
  unfold wordSpace at hP hQ
  induction hP, hQ using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    apply subset_span
    refine ⟨Fin.append u v,?_⟩
    funext z
    simp [wordEval,Fin.prod_univ_add]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ hu hv =>
    rw [add_mul]
    exact Submodule.add_mem _ hu hv
  | add_right _ _ _ _ _ _ hu hv =>
    rw [mul_add]
    exact Submodule.add_mem _ hu hv
  | smul_left _ _ _ _ _ hu =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hu
  | smul_right _ _ _ _ _ hu =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hu

private theorem and_column (φ : R →+* K) {f : Bits n → R} (hf : Deg d f) (y : Bits n) :
    (fun x : Bits n => φ (f (fun i => x i && y i))) ∈ wordSpace K n d := by
  induction hf with
  | const c =>
    have h := (wordSpace K n 0).smul_mem (φ c) one_in_words
    convert h using 1
    funext x
    simp
  | var i =>
    by_cases hi : y i = true
    · apply subset_span
      refine ⟨fun _ : Fin 1 => some i, ?_⟩
      funext x
      simp [wordEval,hi]
    · have hy : y i = false := Bool.eq_false_iff.mpr hi
      simp [hy]
      exact Submodule.zero_mem _
  | add _ _ ha hb =>
    simp only [map_add]
    exact Submodule.add_mem _ ha hb
  | mul _ _ ha hb =>
    simp only [map_mul]
    exact mul_in_words ha hb
  | mono h _ ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [mul_one] using mul_in_words ih (one_in_words (d:=a))

/-- Arbitrary coefficient embeddings, including from the prime field. -/
theorem degree_and_rank (φ : R →+* K) {f : Bits n → R} (hf : Deg d f) :
    Matrix.rank (Matrix.of fun x y : Bits n => φ (f (fun i => x i && y i))) ≤ (n+1)^d := by
  rw [← Matrix.finrank_span_range_col]
  apply le_trans (b := Module.finrank K (wordSpace K n d))
  · apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact and_column φ hf y
  · have h := finrank_range_le_card (R:=K) (wordEval (n:=n) (d:=d) K)
    simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] at h
    exact h

end Columns

private theorem degree_maj {K : Type} [Field K] {n d : ℕ} {P Q R : Bits n → K}
    (hp : Deg d P) (hq : Deg d Q) (hr : Deg d R) :
    Deg (3*d) (fun z => maj3 (P z) (Q z) (R z)) := by
  have h₁ := Deg.add (Deg.add (hp.mul hq) (hp.mul hr)) (hq.mul hr)
  have h₂ := (Deg.const (-2 : K)).mul hp |>.mul hq |>.mul hr
  have h := Deg.add (Deg.mono (by omega : d+d ≤ 3*d) h₁)
    (Deg.mono (by omega : 0+d+d+d ≤ 3*d) h₂)
  convert h using 1
  funext x
  unfold maj3
  ring

/-- Amplify a pointwise probabilistic polynomial and choose a single
approximation for the given list of AND-lifted inputs. -/
theorem degree_sim (K : Type) [Field K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {n d : ℕ} {f : Bits n → Bool} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Bits n → ZMod p) (hG : ∀ w, Deg d (P w))
    (he : ∀ z, 3 * (∑ w, if P w z = ((f z).toNat : ZMod p) then 0 else 1) ≤ Fintype.card Ω)
    (k : ℕ) {I : Type} [Fintype I] (r c : I → Bits n) :
    ∃ A : Matrix (Bits n) (Bits n) K, A.rank ≤ (n+1)^(108*(k+1)^2*d) ∧
      2^k * (∑ i, if A (r i) (c i) = ((f (fun j => r i j && c i j)).toNat : K)
        then 0 else 1) ≤ Fintype.card I := by
  let z (i : I) : Bits n := fun j => r i j && c i j
  obtain ⟨Q,hQ,hE⟩ := boost_fix Deg Deg.mono degree_maj f d k P hG he z
  let φ := ZMod.castHom (show p ∣ p from dvd_refl _) K
  exact ⟨_,degree_and_rank φ hQ,
    (Nat.mul_le_mul_left (2^k) (Finset.sum_le_sum (fun i _ => by
      by_cases h : Q (z i) = ((f (z i)).toNat : ZMod p)
      · change (if φ (Q (z i)) = ((f (z i)).toNat : K) then (0:ℕ) else 1) ≤ _
        simp [h]
      · rw [ite_eq_right h]; split <;> omega))).trans hE⟩

end PHCC

end PartDegreeSim


/-! ## Query -/
section PartQuery

namespace PHCC

/-- Ordinary circuits whose only nonconstant leaves are input bits. -/
inductive QC {n : ℕ} (p W : ℕ) : ℕ → ((Fin n → Bool) → Bool) → Prop
  | input (d : ℕ) (i : Fin n) : QC p W d (fun x => x i)
  | const (d : ℕ) (b : Bool) : QC p W d (fun _ => b)
  | neg {d : ℕ} {f : (Fin n → Bool) → Bool} : QC p W d f → QC p W (d+1) (fun x => !(f x))
  | conj {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W)
      (f : ι → (Fin n → Bool) → Bool) (hs : ∀ i, QC p W d (f i)) :
      QC p W (d+1) (fun x => decide (∀ i, f i x = true))
  | modp {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W) (hp : p ≠ 0)
      (f : ι → (Fin n → Bool) → Bool) (hs : ∀ i, QC p W d (f i)) :
      QC p W (d+1) (fun x => decide ((∑ i, (f i x).toNat) % p = 0))
  | pad {d : ℕ} {f : (Fin n → Bool) → Bool} : QC p W d f → QC p W (d+1) f

def queryLift (F : ℕ → Bool) (n : ℕ) (x : Fin n → Bool) := F (∑ i, (x i).toNat)

namespace QC
open Finset
variable {p W d n u q : ℕ}

theorem up {f : (Fin n → Bool) → Bool} {e : ℕ} (h : QC p W d f) (he : d ≤ e) :
    QC p W e f := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact QC.pad ih

theorem both {f g : (Fin n → Bool) → Bool} (hw : 2 ≤ W)
    (hf : QC p W d f) (hg : QC p W d g) :
    QC p W (d+1) (fun x => f x && g x) := by
  let z := fun i : Bool => if i then f else g
  have hz : ∀ i, QC p W d (z i) := by
    intro i
    cases i
    · exact hg
    · exact hf
  have h := QC.conj (by simpa using hw : Fintype.card Bool ≤ W) z hz
  convert h using 1
  funext x
  simp [z, and_comm]

theorem anyOf {ι : Type} [Fintype ι] (hw : Fintype.card ι ≤ W)
    (f : ι → (Fin n → Bool) → Bool) (hf : ∀ i, QC p W d (f i)) :
    QC p W (d+3) (fun x => decide (∃ i, f i x = true)) := by
  have h := QC.neg (QC.conj hw (fun i x => !(f i x)) (fun i => QC.neg (hf i)))
  convert h using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp

theorem test {f : (Fin n → Bool) → Bool} (hf : QC p W d f) (b : Bool) :
    QC p W (d+1) (fun x => decide (f x = b)) := by
  cases b
  · simpa using QC.neg hf
  · simpa using QC.pad hf

theorem weight_card (x : Fin n → Bool) :
    (∑ i, (x i).toNat) = #(univ.filter fun i => x i = true) := by
  rw [card_filter]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> rfl

theorem weight_neg (x : Fin n → Bool) :
    (∑ i, (!x i).toNat) = n - ∑ i, (x i).toNat := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i = true)
  simp at h
  rw [weight_card (fun i => !x i), weight_card x]
  simp
  omega

/-- Every input bit under AND lifting is a rectangle. -/
theorem lift_and {f : (Fin n → Bool) → Bool} (h : QC p W d f) :
    RC p W d (fun (x y : Fin n → Bool) => f (fun i => x i && y i)) := by
  induction h with
  | input d i => exact RC.rect d (fun x : Fin n → Bool => x i) (fun y : Fin n → Bool => y i)
  | const d b =>
    simpa using (RC.rect (p := p) (W := W) d
      (fun _ : Fin n → Bool => b) (fun _ : Fin n → Bool => true))
  | neg _ ih => exact RC.neg ih
  | conj h f _ ih =>
    exact RC.conj h (fun j (x y : Fin n → Bool) => f j (fun i => x i && y i)) ih
  | modp h hp f _ ih =>
    exact RC.modp h hp (fun j (x y : Fin n → Bool) => f j (fun i => x i && y i)) ih
  | pad _ ih => exact RC.pad ih

end QC

theorem qc_to_rc (F : ℕ → Bool) {n p W d : ℕ} (h : QC p W d (queryLift F n)) :
    RC p W d (Lift Bool.and F n) := h.lift_and

namespace QC

open Finset
variable {p W d n u q : ℕ}

/-- Agreement on all threshold tests up to and including u. -/
private def agrees (u w z : ℕ) : Bool :=
  decide (∀ k : Fin (u+1), decide (k.val ≤ w) = decide (k.val ≤ z))

private theorem profile (w : (Fin n → Bool) → ℕ) (hu : u+1 ≤ W)
    (ht : ∀ k ≤ u, QC p W d (fun x => decide (k ≤ w x))) (z : ℕ) :
    QC p W (d+2) (fun x => agrees u (w x) z) := by
  have h := QC.conj (by simpa using hu : Fintype.card (Fin (u+1)) ≤ W)
    (fun k x => decide (decide (k.val ≤ w x) = decide (k.val ≤ z)))
    (fun k => test (ht k.val (by omega)) _)
  convert h using 1
  funext x
  simp [agrees]

private theorem agrees_iff {w z : ℕ} :
    agrees u w z = true ↔ w = z ∨ (u ≤ w ∧ u ≤ z) := by
  simp only [agrees, decide_eq_true_eq, decide_eq_decide]
  constructor
  · intro h
    by_cases hw : w < u
    · have h₁ := h ⟨w+1, by omega⟩
      have h₂ := h ⟨w, by omega⟩
      simp only at h₁ h₂
      omega
    by_cases hz : z < u
    · have h₁ := h ⟨z+1, by omega⟩
      have h₂ := h ⟨z, by omega⟩
      simp only at h₁ h₂
      omega
    omega
  · intro h k
    omega

private theorem equalOnCenter (F : ℕ → Bool) (hc : Central F n u q)
    {w z : ℕ} (hw : u ≤ w) (hz : z + u ≤ n) (hle : w ≤ z)
    (he : w ≡ z [MOD q]) : F w = F z := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp he
  have heq : z = w + q * k := by omega
  rw [heq] at hz ⊢
  clear heq he hk hle
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hz ⊢
    exact (ih (by omega)).trans (hc _ (by omega) hz)

private def sameClass (n u q w z : ℕ) : Bool :=
  (agrees u w z && agrees u (n-w) (n-z)) && decide (w % q = z % q)

private theorem sameClass_refl (w : ℕ) : sameClass n u q w w = true := by
  simp [sameClass, agrees]

private theorem sameClass_sound (F : ℕ → Bool) (hc : Central F n u q)
    {w z : ℕ} (hw : w ≤ n) (hz : z ≤ n) (h : sameClass n u q w z = true) :
    F w = F z := by
  simp only [sameClass, Bool.and_eq_true, agrees_iff, decide_eq_true_eq] at h
  rcases h with ⟨⟨hl, hr⟩, hm⟩
  by_cases he : w = z
  · rw [he]
  rcases le_total w z with hle | hle
  · exact equalOnCenter F hc (by omega) (by omega) hle hm
  · exact (equalOnCenter F hc (by omega) (by omega) hle hm.symm).symm

/-- Synthesize a function from its residue test and both threshold profiles. -/
theorem assemble (F : ℕ → Bool)
    (hc : Central F n u q) (hn : n+1 ≤ W) (hu : u+1 ≤ W) (hW : 2 ≤ W)
    (ht : ∀ k ≤ u, QC p W d (fun (x : Fin n → Bool) =>
      decide (k ≤ (∑ i, (x i).toNat))))
    (hz : ∀ k ≤ u, QC p W d (fun (x : Fin n → Bool) =>
      decide (k ≤ n - (∑ i, (x i).toNat))))
    (hr : ∀ z : ℕ, QC p W (d+3) (fun (x : Fin n → Bool) =>
      decide ((∑ i, (x i).toNat) % q = z % q))) :
    QC p W (d+8) (queryLift F n) := by
  let f := fun (z : Fin (n+1)) (x : Fin n → Bool) =>
    sameClass n u q ((∑ i, (x i).toNat)) z.val && F z.val
  have hf : ∀ z, QC p W (d+5) (f z) := by
    intro z
    have hl := profile (fun (x : Fin n → Bool) => (∑ i, (x i).toNat)) hu ht z.val
    have hh := profile (fun (x : Fin n → Bool) => n - (∑ i, (x i).toNat))
      hu hz (n - z.val)
    exact both hW (both hW (both hW hl hh) (hr z.val)) (QC.const (d+4) (F z.val))
  have h := anyOf (by simpa using hn : Fintype.card (Fin (n+1)) ≤ W) f hf
  convert h using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [queryLift, f, decide_eq_true_eq, Bool.and_eq_true]
  have hw : (∑ i, (x i).toNat) ≤ n := by
    rw [weight_card]
    simpa using card_le_univ (univ.filter fun i => x i = true)
  constructor
  · intro hwF
    exact ⟨⟨_, Nat.lt_succ_of_le hw⟩, sameClass_refl _, hwF⟩
  · rintro ⟨z, hz, hzF⟩
    exact (sameClass_sound F hc hw (Nat.le_of_lt_succ z.isLt) hz).trans hzF

end QC

/-- Period-one synthesis with arbitrary implementations of both tails. -/
theorem qc_upper_tests (F : ℕ → Bool) {n u W D : ℕ} (hc : Central F n u 1)
    (hw : n+u+2 ≤ W)
    (ht : ∀ k ≤ u, QC 0 W D (fun x : Fin n → Bool => decide (k ≤ ∑ i, (x i).toNat)))
    (hz : ∀ k ≤ u, QC 0 W D (fun x : Fin n → Bool => decide (k ≤ n - ∑ i, (x i).toNat))) :
    QC 0 W (D+8) (queryLift F n) := by
  refine QC.assemble F hc (by omega) (by omega) (by omega) ht hz ?_
  intro z
  convert (QC.const (p := 0) (W := W) (n := n) (D+3) true) using 1
  funext x
  simp [Nat.mod_one]

end PHCC

end PartQuery


/-! ## QueryMod -/
section PartQueryMod

/-! Prime-power residue tests in ordinary circuits on query bits. -/
namespace PHCC
namespace QueryMod
open Finset

private lemma choose_digit {p : ℕ} (hp : p.Prime) (z i : ℕ) :
    z.choose (p ^ i) % p = z / p ^ i % p := by
  let : Fact p.Prime := ⟨hp⟩
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := z) (p := p)
      (k := p ^ (i+1))
    unfold Nat.ModEq at h
    rw [h, Nat.pow_succ', Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ hp.pos, ih, Nat.div_div_eq_div_mul]

private lemma modpow_iff_digits (p z k a : ℕ) :
    z % p ^ a = k % p ^ a ↔ ∀ i : Fin a, z / p ^ i.val % p = k / p ^ i.val % p := by
  induction a with
  | zero => simp [Nat.mod_one]
  | succ a ih =>
    rw [Fin.forall_fin_succ']
    change _ ↔ (∀ i : Fin a, z / p ^ i.val % p = k / p ^ i.val % p) ∧
      z / p ^ a % p = k / p ^ a % p
    rw [← ih]
    constructor
    · intro h
      rw [pow_succ] at h
      exact ⟨by simpa only [Nat.mod_mul_right_mod] using
          congrArg (fun x => x % p ^ a) h,
        by simpa only [Nat.mod_mul_right_div_self] using
          congrArg (fun x => x / p ^ a) h⟩
    · rintro ⟨h₁, h₂⟩
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := k), h₁, h₂]

private lemma bool_count {ι : Type} (s : Finset ι) (f : ι → Bool) :
    ∑ i ∈ s, (f i).toNat = (s.filter fun i => f i = true).card := by
  rw [card_filter]
  exact sum_congr rfl fun i _ => by cases f i <;> simp

/-- Counting the all-true subsets of cardinality t. -/
private lemma subset_count {n : ℕ} (t : ℕ) (f : Fin n → Bool) :
    (∑ S : ↥(powersetCard t (univ : Finset (Fin n))),
      (decide (∀ i : ↥S.val, f i.val = true)).toNat) =
    (∑ i, (f i).toNat).choose t := by
  rw [sum_coe_sort (powersetCard t (univ : Finset (Fin n))) (fun S => (decide (∀ i : ↥S, f i.val = true)).toNat),
    bool_count _ (fun S : Finset (Fin n) => decide (∀ i : ↥S, f i.val = true)), bool_count univ f,
    ← card_powersetCard]
  congr 1
  ext S
  simp [mem_powersetCard, Finset.subset_iff, and_comm]

private lemma offset_test {p : ℕ} (hp : p.Prime) (z t : ℕ) :
    (z + (p - t % p)) % p = 0 ↔ z % p = t % p := by
  have h : t % p + (p - t % p) = p := Nat.add_sub_of_le (Nat.mod_lt t hp.pos).le
  trans (z + (p - t % p) ≡ t % p + (p - t % p) [MOD p])
  · unfold Nat.ModEq
    rw [h, Nat.mod_self]
  · constructor
    · intro hz
      have := Nat.ModEq.add_right_cancel' (p - t % p) hz
      simpa only [Nat.ModEq, Nat.mod_mod] using this
    · intro hz
      apply Nat.ModEq.add_right
      simpa only [Nat.ModEq, Nat.mod_mod] using hz

variable {N : ℕ}

/-- A modular gate can test any residue by adding fewer than or equal to p ones. -/
private lemma qc_mod_test {p W d : ℕ} {ι : Type} [Fintype ι]
    (hp : p.Prime) (f : ι → (Fin N → Bool) → Bool) (hf : ∀ i, QC p W d (f i))
    (hw : Fintype.card ι + p ≤ W) (t : ℕ) :
    QC p W (d + 1) (fun x => decide ((∑ i, (f i x).toNat) % p = t % p)) := by
  let F : (ι ⊕ Fin (p - t % p)) → (Fin N → Bool) → Bool :=
    Sum.elim f (fun _ _ => true)
  have bound : Fintype.card (ι ⊕ Fin (p - t % p)) ≤ W := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hF : ∀ i, QC p W d (F i) := by
    rintro (i | _)
    · exact hf i
    · exact QC.const d true
  have gate := QC.modp bound hp.ne_zero F hF
  refine Eq.mp (congrArg (QC p W (d+1)) ?_) gate
  funext x
  simp only [Fintype.sum_sum_type, F, Sum.elim_inl, Sum.elim_inr,
    Bool.toNat_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    offset_test hp]

/-- One layer of conjunctions enumerates the t-subsets. -/
private lemma qc_choose_test {n p W d t : ℕ} (hp : p.Prime)
    (f : Fin n → (Fin N → Bool) → Bool) (hf : ∀ i, QC p W d (f i))
    (hn : n ≤ W) (hw : n.choose t + p ≤ W) (k : ℕ) :
    QC p W (d + 2) (fun x => decide ((∑ i, (f i x).toNat).choose t % p = k % p)) := by
  let I := powersetCard t (univ : Finset (Fin n))
  let F : ↥I → (Fin N → Bool) → Bool :=
    fun S x => decide (∀ i : ↥S.val, f i.val x = true)
  have bound : Fintype.card ↥I + p ≤ W := by
    simpa only [I, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] using hw
  have hF : ∀ i, QC p W (d+1) (F i) := by
    intro S
    refine QC.conj ?_ (fun i : ↥S.val => f i.val) (fun i => hf i.val)
    simpa using (card_le_univ S.val).trans (by simpa using hn)
  have gate := qc_mod_test hp F hF bound k
  refine Eq.mp (congrArg (QC p W (d+2)) ?_) gate
  funext x
  dsimp only [F, I]
  rw [subset_count t (fun i => f i x)]

private lemma modpow_width {n p q t : ℕ} (ht : t ≤ q) :
    n.choose t + p ≤ (n + p + 2) ^ (q + 1) := by
  let B := n + p + 2
  have hB : 0 < B := by unfold B; omega
  have h₁ : n.choose t ≤ B ^ q := (Nat.choose_le_pow n t).trans
    ((Nat.pow_le_pow_left (show n ≤ B by unfold B; omega) t).trans
      (Nat.pow_le_pow_right hB ht))
  have h₂ : p ≤ B ^ q * p := Nat.le_mul_of_pos_left p (pow_pos hB q)
  calc
    _ ≤ B ^ q + B ^ q * p := Nat.add_le_add h₁ h₂
    _ = B ^ q * (1 + p) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ B ^ q * B := Nat.mul_le_mul_left _ (by unfold B; omega)
    _ = _ := (pow_succ B q).symm

end QueryMod

open QueryMod in
/-- The base-p digit tests take three layers, also for the trivial modulus p^0. -/
theorem qc_modpow {N n p d a W : ℕ} (hp : Nat.Prime p)
    (f : Fin n → (Fin N → Bool) → Bool) (hf : ∀ i, QC p W d (f i))
    (hw : (n+p+2)^(p^a+1) ≤ W) (k : ℕ) :
    QC p W (d+3) (fun x => decide ((∑ i, (f i x).toNat) % p^a = k % p^a)) := by
  have hn : n ≤ W := (show n ≤ n+p+2 by omega).trans
    ((Nat.le_self_pow (Nat.succ_ne_zero (p^a)) _).trans hw)
  have ha : Fintype.card (Fin a) ≤ W := by
    rw [Fintype.card_fin]
    have hap : a ≤ p ^ a := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le a)
    exact hap.trans (((Nat.lt_two_pow_self (n := p ^ a)).le).trans
      (((Nat.pow_le_pow_left (show 2 ≤ n+p+2 by omega) (p ^ a)).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))).trans hw))
  let F : Fin a → (Fin N → Bool) → Bool := fun i x =>
    decide ((∑ j, (f j x).toNat).choose (p ^ i.val) % p = k / p ^ i.val % p)
  have hF : ∀ i, QC p W (d+2) (F i) := by
    intro i
    exact qc_choose_test hp f hf hn
      ((modpow_width (Nat.pow_le_pow_right hp.pos i.isLt.le)).trans hw)
      (k / p ^ i.val)
  have gate := QC.conj ha F hF
  refine Eq.mp (congrArg (QC p W (d+3)) ?_) gate
  funext x
  simp only [F, decide_eq_true_eq, choose_digit hp, modpow_iff_digits p _ _ a]

end PHCC

end PartQueryMod


/-! ## QueryUpper -/
section PartQueryUpper

/-!
# Symmetric query circuits with a prime-power central period

The construction uses only coordinate input gates, never rectangles.
The two tails use small subsets of positions. The middle uses digit
tests on the ordinary Hamming weight.
-/

namespace PHCC
namespace QC
open Finset

theorem widen {n p W W' d : ℕ} {f : (Fin n → Bool) → Bool}
    (h : QC p W d f) (hw : W ≤ W') : QC p W' d f := by
  induction h with
  | input d i => exact .input d i
  | const d b => exact .const d b
  | neg _ ih => exact .neg ih
  | conj h f _ ih => exact .conj (h.trans hw) f ih
  | modp h hp f _ ih => exact .modp (h.trans hw) hp f ih
  | pad _ ih => exact .pad ih

theorem allow {n p W d : ℕ} {f : (Fin n → Bool) → Bool}
    (h : QC 0 W d f) : QC p W d f := by
  induction h with
  | input d i => exact .input d i
  | const d b => exact .const d b
  | neg _ ih => exact .neg ih
  | conj h f _ ih => exact .conj h f ih
  | modp _ hp _ _ _ => exact (hp rfl).elim
  | pad _ ih => exact .pad ih

/-- A threshold of input literals as a disjunction over witnesses. -/
private theorem literalThreshold {n p W : ℕ}
    (f : Fin n → (Fin n → Bool) → Bool) (hf : ∀ i, QC p W 1 (f i))
    (hn : n ≤ W) (k : ℕ) (hw : n^k ≤ W) :
    QC p W 5 (fun x => decide (k ≤ ∑ i, (f i x).toNat)) := by
  let T := (univ : Finset (Fin n)).powersetCard k
  have ht : Fintype.card ↥T ≤ W := by
    unfold T
    rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow n k).trans hw
  let g := fun (S : ↥T) (x : Fin n → Bool) =>
    decide (∀ i : ↥S.val, f i.val x = true)
  have hg : ∀ S, QC p W 2 (g S) := by
    intro S
    have hs : Fintype.card ↥S.val ≤ W := by
      rw [Fintype.card_coe]
      exact (card_le_univ S.val).trans (by simpa using hn)
    exact QC.conj hs (fun i => f i.val) (fun i => hf i.val)
  have h := anyOf ht g hg
  convert h using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, weight_card (fun i => f i x), g]
  constructor
  · intro hk
    obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq hk
    exact ⟨⟨S, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩,
      fun i => (mem_filter.mp (hsub i.property)).2⟩
  · rintro ⟨S, hs⟩
    have hcard := (mem_powersetCard.mp S.property).2
    rw [← hcard]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hs ⟨i,hi⟩⟩

end QC

/-- Ordinary circuit synthesis, with a common depth bound for comparison
with the rectangle model. -/
theorem qc_upper (F : ℕ → Bool) {n u q p : ℕ}
    (hq : q = 1 ∨ (p.Prime ∧ ∃ a : ℕ, q = p^a)) (hc : Central F n u q) :
    QC p ((n+p+2)^(u+q+2)) 24 (queryLift F n) := by
  let W := (n+p+2)^(u+q+2)
  have hB : 2 ≤ n+p+2 := by omega
  have hBW : n+p+2 ≤ W := Nat.le_self_pow (by omega : u+q+2 ≠ 0) _
  have hn : n + 1 ≤ W := by omega
  have hu : u+1 ≤ W := (Nat.lt_two_pow_self (n := u)).trans_le
    ((Nat.pow_le_pow_left hB u).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hw : (n+p+2)^(q+1) ≤ W := Nat.pow_le_pow_right (by omega) (by omega)
  have ht : ∀ k ≤ u, n^k ≤ W := fun k hk =>
    (Nat.pow_le_pow_left (by omega : n ≤ n+p+2) k).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine QC.up (QC.assemble (d := 5) (p := p) F hc hn hu (by omega) ?_ ?_ ?_) (by decide)
  · intro k hk
    exact QC.literalThreshold (fun i (x : Fin n → Bool) => x i) (QC.input 1)
      (by omega) k (ht k hk)
  · intro k hk
    have h := QC.literalThreshold (p := p) (fun i (x : Fin n → Bool) => !(x i))
      (fun i => QC.neg (QC.input 0 i)) (by omega) k (ht k hk)
    simp_rw [QC.weight_neg] at h
    exact h
  · intro z
    rcases hq with rfl | ⟨hp, a, rfl⟩
    · convert (QC.const (p := p) (W := W) (n := n) 8 true) using 1
      funext x
      simp [Nat.mod_one]
    · exact qc_modpow hp (fun i (x : Fin n → Bool) => x i) (QC.input 5) hw z

end PHCC

end PartQueryUpper


/-! ## QuerySmall -/
section PartQuerySmall

/-!
# Counting a polylogarithmic number of flags with ordinary circuits

A node guesses a tuple of lower bounds on the child counts whose sum reaches
the threshold. Each guess requires a single AND of child thresholds. A tree
of branching factor b = ⌊√(log₂ n)⌋ has enough leaves at constant height,
and the number of guesses at each node is eventually at most n.
-/
namespace PHCC

open Filter Finset

namespace QuerySmall

variable {n d W b m : ℕ}

/-- Combine b children, each counting m bits, by a disjunction of conjunctions. -/
private theorem node (hb : b ≤ W) (hw : (m+1)^b ≤ W)
    (f : Fin b → Fin m → (Fin n → Bool) → Bool)
    (hf : ∀ i t, QC 0 W d (fun x => decide (t ≤ ∑ j, (f i j x).toNat)))
    (t : ℕ) :
    QC 0 W (d+4) (fun x => decide (t ≤ ∑ i, ∑ j, (f i j x).toNat)) := by
  let count (i : Fin b) (x : Fin n → Bool) := ∑ j, (f i j x).toNat
  let P (a : Fin b → Fin (m+1)) := t ≤ ∑ i, (a i).val
  let _ : DecidablePred P := fun a => Nat.decLe _ _
  have hP : Fintype.card {a // P a} ≤ W := by
    refine (Fintype.card_subtype_le P).trans ?_
    simpa only [Fintype.card_fun, Fintype.card_fin] using hw
  let G (a : {a // P a}) (x : Fin n → Bool) :=
    decide (∀ i, decide ((a.val i).val ≤ count i x) = true)
  have hG : ∀ a, QC 0 W (d+1) (G a) := by
    intro a
    have hc := QC.conj (by simpa using hb : Fintype.card (Fin b) ≤ W)
      (fun i x => decide ((a.val i).val ≤ count i x)) (fun i => hf i _)
    convert hc using 1
    funext x
    simp [G]
  have h := QC.anyOf hP G hG
  convert h using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [G, decide_eq_true_eq]
  constructor
  · intro ht
    have hbound (i : Fin b) : count i x < m+1 := by
      apply Nat.lt_succ_of_le
      unfold count
      refine (sum_le_sum fun j _ => Bool.toNat_le (f i j x)).trans ?_
      simp
    exact ⟨⟨fun i => ⟨count i x, hbound i⟩, ht⟩, fun _ => le_rfl⟩
  · rintro ⟨a, ha⟩
    exact le_trans (show t ≤ ∑ i, (a.val i).val from a.property)
      (sum_le_sum fun i _ => ha i)

/-- A full b-ary tree of height k needs four additional layers per level. -/
private theorem tree (k : ℕ) (hb : 0 < b) (hbW : b ≤ W) (hw : (b^k+1)^b ≤ W)
    (f : Fin (b^k) → (Fin n → Bool) → Bool) (hf : ∀ i, QC 0 W d (f i)) (t : ℕ) :
    QC 0 W (d+4*k) (fun x => decide (t ≤ ∑ i, (f i x).toNat)) := by
  induction k generalizing t with
  | zero =>
    revert f
    rw [Nat.pow_zero, Nat.mul_zero, Nat.add_zero]
    intro f hf
    simp only [Fin.sum_univ_one]
    match t with
    | 0 => simpa using (QC.const (n := n) (p := 0) (W := W) d true)
    | 1 =>
      convert hf 0 using 1
      funext x
      cases f 0 x <;> rfl
    | u+2 =>
      convert (QC.const (n := n) (p := 0) (W := W) d false) using 1
      funext x
      have h : ¬u + 2 ≤ (f 0 x).toNat := by
        have := Bool.toNat_le (f 0 x)
        omega
      simp [h]
  | succ k ih =>
    let e : (Fin b × Fin (b^k)) ≃ Fin (b^(k+1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ'])
    have hsmall : (b^k+1)^b ≤ W :=
      (Nat.pow_le_pow_left (Nat.add_le_add_right
        (Nat.pow_le_pow_right hb (Nat.le_succ k)) 1) b).trans hw
    have h := node hbW hsmall (fun i j => f (e (i,j)))
      (fun i => ih hsmall _ (fun j => hf (e (i,j)))) t
    rw [Nat.mul_succ, ← Nat.add_assoc]
    convert h using 1
    funext x
    have he := e.sum_comp (fun i => (f i x).toNat)
    rw [Fintype.sum_prod_type] at he
    simp only [he]

/-- Unused leaves compute the constant zero. -/
private theorem padded (k : ℕ) (hb : 0 < b) (hbW : b ≤ W) (hw : (b^k+1)^b ≤ W)
    (hm : m ≤ b^k) (f : Fin m → (Fin n → Bool) → Bool)
    (hf : ∀ i, QC 0 W d (f i)) (t : ℕ) :
    QC 0 W (d+4*k) (fun x => decide (t ≤ ∑ i, (f i x).toNat)) := by
  let g (i : Fin (b^k)) : (Fin n → Bool) → Bool :=
    if h : i.val < m then f ⟨i.val, h⟩ else fun _ => false
  have hg (i : Fin (b^k)) : QC 0 W d (g i) := by
    unfold g
    split
    · exact hf _
    · exact QC.const d false
  have h := tree k hb hbW hw g hg t
  convert h using 1
  funext x
  have he : ∑ i, (f i x).toNat = ∑ i, (g i x).toNat := by
    refine Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm) _ _ ?_ ?_
    · intro i hi
      have hi' : ¬ i.val < m := fun hlt => hi ⟨⟨i.val, hlt⟩, rfl⟩
      simp [g, hi']
    · intro i
      simp [g]
  simp only [he]

end QuerySmall

/-- At any fixed polynomial in log(n) many inputs, every threshold can
be computed using fixed additional depth and fan-in at most n+2. -/
theorem query_small_count (m : ℕ → ℕ) (hm : PL m) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ {d W : ℕ}, n+2 ≤ W →
      ∀ (f : Fin (m n) → (Fin n → Bool) → Bool), (∀ i, QC 0 W d (f i)) →
      ∀ t : ℕ, QC 0 W (d+D) (fun x => decide (t ≤ ∑ i, (f i x).toNat)) := by
  obtain ⟨k, hk⟩ := hm
  refine ⟨4*(4*k), ?_⟩
  filter_upwards [hk, SmallCount.branching k] with n hn htree
  obtain ⟨b, hb, hbn, hcap, hw⟩ := htree
  intro d W hW f hf t
  exact QuerySmall.padded (4*k) hb (by omega) (by omega) (hn.trans hcap) f hf t

end PHCC

end PartQuerySmall


/-! ## QueryPoly -/
section PartQueryPoly

/-!
# Polynomial-size ordinary circuits for eventually constant central intervals

For each of the two tails use input literals as flags. A bucket's flag is
the OR over literals hashing to that bucket. The same perfect hash family
and the same counting argument work for positive and negative literals.
-/

namespace PHCC

open Finset Filter

namespace QueryPoly

variable {n m W D u : ℕ}

private def bucket (f : Fin n → (Fin n → Bool) → Bool) (h : Fin n → Fin m)
    (b : Fin m) (x : Fin n → Bool) : Bool :=
  decide (b ∈ (univ.filter fun j => f j x = true).image h)

private theorem bucket_count (f : Fin n → (Fin n → Bool) → Bool)
    (h : Fin n → Fin m) (x : Fin n → Bool) :
    (∑ b, (bucket f h b x).toNat) = #((univ.filter fun j => f j x = true).image h) := by
  rw [QC.weight_card (fun b => bucket f h b x)]
  simp only [bucket, decide_eq_true_eq, filter_mem_eq_inter, univ_inter]

private theorem bucket_qc (f : Fin n → (Fin n → Bool) → Bool)
    (hf : ∀ j, QC 0 W 1 (f j)) (hn : n ≤ W) (h : Fin n → Fin m) (b : Fin m) :
    QC 0 W 4 (bucket f h b) := by
  have hc := QC.anyOf (by simpa using hn : Fintype.card (Fin n) ≤ W)
    (fun j x => if h j = b then f j x else false) (p := 0) (d := 1) (by
      intro j
      by_cases he : h j = b
      · simpa [he] using hf j
      · simpa [he] using QC.const (n := n) (p := 0) (W := W) 1 false)
  convert hc using 1
  funext x
  simp [bucket, and_comm]

private theorem threshold (f : Fin n → (Fin n → Bool) → Bool)
    (hf : ∀ j, QC 0 W 1 (f j)) (hn : n+1 ≤ W)
    (h : Fin (n+1) → Fin n → Fin m)
    (hh : ∀ U : Finset (Fin n), U.card ≤ u → ∃ i, Set.InjOn (h i) (↑U : Set (Fin n)))
    (count : ∀ (a : Fin m → (Fin n → Bool) → Bool),
      (∀ i, QC 0 W 4 (a i)) → ∀ t : ℕ, QC 0 W (4+D)
        (fun x => decide (t ≤ ∑ i, (a i x).toNat)))
    (t : ℕ) (ht : t ≤ u) :
    QC 0 W (4+D+3) (fun x => decide (t ≤ ∑ i, (f i x).toNat)) := by
  have hc := QC.anyOf (by simpa using hn : Fintype.card (Fin (n+1)) ≤ W)
    (fun i (x : Fin n → Bool) => decide (t ≤ ∑ b, (bucket f (h i) b x).toNat))
    (fun i => count (bucket f (h i)) (bucket_qc f hf (by omega) (h i)) t)
  convert hc using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, bucket_count, QC.weight_card (fun i => f i x)]
  exact Polynomial.threshold_image h hh _ ht

end QueryPoly

/-- A constant central interval with polylogarithmic tails gives
polynomial-size, fixed-depth ordinary circuits with linear fan-in. -/
theorem query_poly_upper_linear (F : ℕ → ℕ → Bool) (u : ℕ → ℕ) (hu : PL u)
    (hc : ∀ᶠ n in atTop, Central (F n) n (u n) 1) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ W, 2*n+2 ≤ W → QC 0 W D (queryLift (F n) n) := by
  have hm : PL (fun n => 2 * (u n)^2 + 2) :=
    ((PL.const 2).mul (hu.pow 2)).add (PL.const 2)
  obtain ⟨D, hD⟩ := query_small_count _ hm
  refine ⟨4+D+3+8, ?_⟩
  filter_upwards [hc, hD, hu.small] with n hcen hcount hsmall
  intro W hW
  obtain ⟨h, hh⟩ := perfect_hash n (u n)
  have hn : n+1 ≤ W := by omega
  have count := hcount (d := 4) (W := W) (by omega)
  refine qc_upper_tests (F n) hcen (by omega)
    (QueryPoly.threshold (fun i x => x i) (QC.input 1) hn h hh count) ?_
  intro k hk
  have ht := QueryPoly.threshold (fun i x => !(x i))
    (fun i => QC.neg (QC.input 0 i)) hn h hh count k hk
  simp_rw [QC.weight_neg] at ht
  exact ht

theorem query_poly_upper (F : ℕ → ℕ → Bool) (u : ℕ → ℕ) (hu : PL u)
    (hc : ∀ᶠ n in atTop, Central (F n) n (u n) 1) :
    ∃ D C : ℕ, ∀ᶠ n in atTop, QC 0 ((n+2)^C) D (queryLift (F n) n) := by
  obtain ⟨D, hD⟩ := query_poly_upper_linear F u hu hc
  refine ⟨D, 2, ?_⟩
  filter_upwards [hD] with n hn
  exact hn _ (by nlinarith)

end PHCC

end PartQueryPoly


/-! ## QueryFamilies -/
section PartQueryFamilies

/-!
# Classifications for ordinary symmetric circuits

Substituting AND for each input coordinate preserves depth and fan-in.
This lets the rectangle lower bounds apply to ordinary circuits. In the
other direction, the constructions use only literals and constants as
leaves. The geometric hypotheses are needed only for necessity.
-/

namespace PHCC
open Filter

/-- Fixed-depth ordinary circuits of quasipolynomial fan-in. -/
def QQuery (p : ℕ) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧ ∀ᶠ n in atTop, QC p (2^(b n)) d (queryLift (F n) n)

/-- Fixed-depth ordinary circuits of polynomial fan-in. -/
def PolyQuery (p : ℕ) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ d C : ℕ, ∀ᶠ n in atTop, QC p ((n+2)^C) d (queryLift (F n) n)

variable {F : ℕ → ℕ → Bool} {p : ℕ}

theorem QQuery.lift_and (h : QQuery p F) : QRect p Bool.and F := by
  obtain ⟨d, b, hb, hc⟩ := h
  exact ⟨d, b, hb, hc.mono fun n hn => qc_to_rc (F n) hn⟩

theorem PolyQuery.lift_and (h : PolyQuery p F) : PolyRect p Bool.and F := by
  obtain ⟨d, C, hc⟩ := h
  exact ⟨d, C, hc.mono fun n hn => qc_to_rc (F n) hn⟩

theorem PolyQuery.to_quasi (h : PolyQuery p F) : QQuery p F := by
  obtain ⟨d, C, hc⟩ := h
  obtain ⟨b, hb, hw⟩ := (PL.const C).exponential 0
  refine ⟨d, b, hb, ?_⟩
  filter_upwards [hc, hw] with n hd hn
  exact hd.widen hn

theorem query_mod_sufficient (hp : p.Prime) (h : PrimePeriod F 1 p) :
    QQuery p F := by
  obtain ⟨u, a, hu, ha, hc⟩ := h
  obtain ⟨b, hb, hw⟩ := ((hu.add ha).add (PL.const 2)).exponential p
  refine ⟨24, b, hb, ?_⟩
  filter_upwards [hc, hw] with n hn hn'
  rw [Nat.one_mul] at hn
  exact (qc_upper (F n) (.inr ⟨hp, a n, rfl⟩) hn).widen hn'

theorem query_poly_sufficient (h : ShortPeriod F 1) : PolyQuery 0 F := by
  obtain ⟨u, hu, hc⟩ := h
  exact query_poly_upper F u hu hc

/-- Prime-modular quasipolynomial-size classification. -/
theorem query_mod_iff (hp : p.Prime) (geo : Geometry p) :
    QQuery p F ↔ PrimePeriod F 1 p :=
  ⟨fun h => mod_necessary and_dep (.inl rfl) and_type hp geo h.lift_and,
    query_mod_sufficient hp⟩

/-- Ordinary quasipolynomial-size classification. -/
theorem query_ph_iff (geo2 : Geometry 2) (geo3 : Geometry 3) :
    QQuery 0 F ↔ ShortPeriod F 1 :=
  ⟨fun h => ph_necessary and_dep (.inl rfl) and_type geo2 geo3 h.lift_and,
    fun h => (query_poly_sufficient h).to_quasi⟩

/-- Ordinary polynomial-size classification. -/
theorem query_poly_iff (geo2 : Geometry 2) (geo3 : Geometry 3) :
    PolyQuery 0 F ↔ ShortPeriod F 1 :=
  ⟨fun h => (query_ph_iff geo2 geo3).mp h.to_quasi, query_poly_sufficient⟩

/-- The prime-modular AND lift preserves quasipolynomial computability
in both directions. -/
theorem query_mod_lifting (hp : p.Prime) (geo : Geometry p) :
    QQuery p F ↔ QRect p Bool.and F :=
  ⟨QQuery.lift_and, fun h => query_mod_sufficient hp
    (mod_necessary and_dep (.inl rfl) and_type hp geo h)⟩

/-- For the non-modular AND lift the ordinary circuit can have polynomial
fan-in even when the rectangle circuit has quasipolynomial fan-in. -/
theorem query_ph_lifting (geo2 : Geometry 2) (geo3 : Geometry 3) :
    PolyQuery 0 F ↔ QRect 0 Bool.and F :=
  ⟨fun h => h.to_quasi.lift_and, fun h => query_poly_sufficient
    (ph_necessary and_dep (.inl rfl) and_type geo2 geo3 h)⟩

end PHCC

end PartQueryFamilies


/-! ## ListLower -/
section PartListLower

/-! Lower bounds for pointwise approximants via the same rank obstruction.
The ambient parameter n need not equal the number N(n) of gadget uses. -/
namespace PHCC
open Filter
variable {X Y : Type} [Fintype X] [Fintype Y] {p s : ℕ} {g : X → Y → Bool}

def ListApprox (K : Type) [Field K] [DecidableEq K]
    {U V : Type} [Fintype U] [Fintype V] (f : U → V → Bool) (k B : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (r : I → U) (c : I → V), ∃ A : Matrix U V K,
    A.rank ≤ 2^B ∧ 2^k * (∑ i, if A (r i) (c i) = ((f (r i) (c i)).toNat : K)
      then 0 else 1) ≤ Fintype.card I

theorem period_of_lists (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (N : ℕ → ℕ) (F : ℕ → ℕ → Bool) (B : ℕ → ℕ) (hB : PL B)
    (h : ∀ (K : Type) [Field K] [DecidableEq K] [CharP K p], ∀ᶠ n in atTop,
      ListApprox K (Lift g (F n) (N n)) (Nat.log 2 n + 2 + 32) (B n)) :
    ∃ u a : ℕ → ℕ, PL u ∧ PL (fun n => p^(a n)) ∧
      ∀ᶠ n in atTop, Central (F n) (N n) (u n) (s*p^(a n)) := by
  classical
  obtain ⟨K,hK,halg,hchar,hprice⟩ := geo
  let _ : Fact p.Prime := ⟨hp⟩
  let l := fun n => Nat.log 2 n + 2 + B n + 8
  let m := fun n => (l n)^2
  have hm : PL m := ((PL.base.add hB).add (PL.const 8)).pow 2
  choose a ha using fun n => prime_cover p (m n) hp
  have hq : PL (fun n => p^(a n)) :=
    ((PL.const p).mul (hm.add (PL.const 1))).mono (Eventually.of_forall fun n => (ha n).2)
  refine ⟨_,a,(PL.const 5).mul hm,hq,?_⟩
  obtain ⟨t,e,ht,he,hpad⟩ := gadget_padded_reduction g hg
  have hts : t = s := by have := he.trans hx.symm; omega
  subst t
  filter_upwards [hm.small,h K] with n hn hlist
  by_cases hsize : 2*m n ≤ N n
  · have hw : m n + 1 ≤ 2^(Nat.log 2 n + 2) :=
      (Nat.succ_le_of_lt (hn.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hlarge : 64 ≤ m n :=
      Nat.pow_le_pow_left (show 8 ≤ l n by unfold l; omega) 2
    apply undo_orient (e:=e)
    apply period_of_approximants (K:=K) (B:=B n) (p:=p) (l:=l n)
      _ (hprice (m n) hlarge) rfl hlarge hw (by unfold l; omega) hs (ha n).1
    intro j hj hj'
    obtain ⟨A,C,hac⟩ := hpad (m n) (N n) j (by omega) (by omega)
    obtain ⟨D,hr,herr⟩ := hlist (fun w : Bits (m n) × Bits (m n) => A w.1) (fun w => C w.2)
    refine ⟨D.submatrix A C,(D.rank_submatrix_le A C).trans hr,?_⟩
    have hval (x y : Bits (m n)) : orient (F n) (N n) e (j+s*bitOverlap x y) =
        Lift g (F n) (N n) (A x) (C y) := by rw [← hac x y,lift_flipped]
    simpa only [wrong,Matrix.submatrix_apply,hval] using herr
  · intro j h₁ h₂; omega

def AtDegree (N : ℕ → ℕ) (F : ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  ∃ d : ℕ → ℕ, PL d ∧ ∀ᶠ n in atTop,
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits (N n) → ZMod p),
      (∀ w, Deg (d n) (P w)) ∧ ∀ z, 3 * (∑ w, if P w z =
        ((queryLift (F n) (N n) z).toNat : ZMod p) then 0 else 1) ≤ Fintype.card Ω

def AtQuery (N : ℕ → ℕ) (F : ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧ ∀ᶠ n in atTop,
    QC p (2^(b n)) d (queryLift (F n) (N n))

theorem degree_necessary_at (hp : p.Prime) (geo : Geometry p)
    {N : ℕ → ℕ} {F : ℕ → ℕ → Bool} (hN : ∀ n, N n ≤ n)
    (h : AtDegree N F p) : AtPeriod N F p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,hd,hP⟩ := h
  have hD := ((PL.const 108).mul (((PL.base.add (PL.const 32)).add (PL.const 1)).pow 2)).mul hd
  obtain ⟨B,hB,hbound⟩ := hD.exponential 0
  have hres := period_of_lists and_dep (.inl rfl) and_type hp geo N F B hB (by
    intro K _ _ _
    filter_upwards [hP,hbound] with n hn hb
    obtain ⟨Ω,hf,hnon,P,hG,he⟩ := hn
    intro I _ r c
    obtain ⟨A,hr,herr⟩ := degree_sim K p (f:=queryLift (F n) (N n)) P hG he
      (Nat.log 2 n + 2 + 32) r c
    refine ⟨A,hr.trans ((Nat.pow_le_pow_left ?_ _).trans hb),herr⟩
    have := hN n
    omega)
  simpa only [AtPeriod,one_mul] using hres

theorem query_of_period_at (hp : p.Prime) {N : ℕ → ℕ} {F : ℕ → ℕ → Bool}
    (hN : ∀ n, N n ≤ n) (h : AtPeriod N F p) : AtQuery N F p := by
  obtain ⟨u,a,hu,ha,hc⟩ := h
  obtain ⟨b,hb,hw⟩ := ((hu.add ha).add (PL.const 2)).exponential p
  refine ⟨24,b,hb,?_⟩
  filter_upwards [hc,hw] with n h1 h2
  apply (qc_upper (F n) (p:=p) (.inr ⟨hp,a n,rfl⟩) h1).widen
  exact (Nat.pow_le_pow_left (by have := hN n; omega) _).trans h2

theorem degree_necessary (hp : p.Prime) (geo : Geometry p) {F : ℕ → ℕ → Bool}
    (h : PLDegree p F) : PrimePeriod F 1 p := by
  have hh := degree_necessary_at hp geo (N:=id) (F:=F) (fun _ => le_rfl) h
  simpa only [PrimePeriod,AtPeriod,id_eq,one_mul] using hh

end PHCC

end PartListLower


/-! ## RandomMask -/
section PartRandomMask

/-!
# Random binary masks for linear tests

Keep a single rectangular array of random bits, including any unused rows
and columns. For each nonzero input, flipping one bit in the next row pairs
the arrays that passed the previous tests. At most one array in each pair
passes the new test.
-/

namespace PHCC

open Finset

private theorem prefix_masks {ι K : Type} [Fintype ι] [Field K] [DecidableEq K]
    {s W k : ℕ} (e : ι ↪ Fin W) (hk : k ≤ s) (x : ι → K) (hx : ¬ ∀ i, x i = 0) :
    2^k * (∑ w : Fin s → Fin W → Bool,
      if (∀ j : Fin s, j.val < k → (∑ i, (w j (e i)).toNat * x i) = 0)
        then 1 else 0) ≤ Fintype.card (Fin s → Fin W → Bool) := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp hx
  let dot (w : Fin s → Fin W → Bool) (j : Fin s) :=
    ∑ a, (w j (e a)).toNat * x a
  let pass (t : ℕ) (w : Fin s → Fin W → Bool) :=
    ∀ j : Fin s, j.val < t → dot w j = 0
  let z (t : ℕ) (w : Fin s → Fin W → Bool) := if pass t w then 1 else (0:ℕ)
  change 2^k * (∑ w, z k w) ≤ _
  induction k with
  | zero => simp [z, pass]
  | succ k ih =>
    let r : Fin s := ⟨k, hk⟩
    let flip (w : Fin s → Fin W → Bool) (j : Fin s) (a : Fin W) :=
      if j = r ∧ a = e i then !(w j a) else w j a
    have hinv : Function.Involutive flip := by
      intro w
      funext j a
      by_cases h : j = r ∧ a = e i <;> simp [flip, h]
    let T := hinv.toPerm flip
    have diff (w : Fin s → Fin W → Bool) : dot w r ≠ dot (T w) r := by
      change dot w r ≠ dot (flip w) r
      apply sub_ne_zero.mp
      unfold dot
      rw [← sum_sub_distrib, sum_eq_single i]
      · cases h : w r (e i) <;> simp [flip, h, hi]
      · intro a _ ha
        simp [flip, ha]
      · simp
    have pair (w : Fin s → Fin W → Bool) : z (k+1) (T w) + z (k+1) w ≤ z k w := by
      have left : pass (k+1) (T w) → pass k w := by
        intro h j hj
        have hjr : j ≠ r := fun h => (by subst j; exact (Nat.lt_irrefl k) hj)
        have he : dot (T w) j = dot w j := by
          change dot (flip w) j = dot w j
          simp [dot, flip, hjr]
        exact he ▸ h j (by omega)
      have right : pass (k+1) w → pass k w := fun h j hj => h j (by omega)
      by_cases h : pass (k+1) w
      · have h' : ¬ pass (k+1) (T w) := fun ht =>
          diff w ((h r (Nat.lt_succ_self k)).trans (ht r (Nat.lt_succ_self k)).symm)
        simp [z, h, h', right h]
      · by_cases ht : pass (k+1) (T w)
        · simp [z, h, ht, left ht]
        · simp [z, h, ht]
    have hsum := sum_le_sum (s := univ) fun w _ => pair w
    rw [sum_add_distrib, Equiv.sum_comp T (z (k+1)), ← two_mul] at hsum
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hsum).trans (ih (by omega))

/-- A uniform s-by-W array provides k binary masks on any set of at most W
coordinates. A fixed nonzero vector passes every test with probability at most
two to the power minus k. The zero vector never contributes to the error. -/
theorem mask_bad {ι K : Type} [Fintype ι] [Field K] [DecidableEq K]
    {s W k : ℕ} (hw : Fintype.card ι ≤ W) (hk : k ≤ s) :
    ∃ mask : (Fin s → Fin W → Bool) → Fin k → ι → K,
      (∀ w j i, mask w j i = 0 ∨ mask w j i = 1) ∧
      ∀ x : ι → K, 2^k * (∑ w,
        if ((∀ j, (∑ i, mask w j i * x i) = 0) ∧ ¬ ∀ i, x i = 0) then 1 else 0)
          ≤ Fintype.card (Fin s → Fin W → Bool) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hw : Fintype.card ι ≤ Fintype.card (Fin W))
  refine ⟨fun w j i => ((w (Fin.castLE hk j) (e i)).toNat : K), ?_, ?_⟩
  · intro w j i
    cases h : w (Fin.castLE hk j) (e i) <;> simp [h]
  · intro x
    by_cases hx : ∀ i, x i = 0
    · simp [hx]
    refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) (prefix_masks e hk x hx)
    intro w _
    split
    · rename_i h
      have hp (j : Fin s) (hj : j.val < k) : (∑ i, (w j (e i)).toNat * x i) = 0 :=
        h.1 ⟨j.val, hj⟩
      rw [ite_eq_left hp]
    · exact Nat.zero_le _

end PHCC

end PartRandomMask


/-! ## QueryDegree -/
section PartQueryDegree

/-!
# Pointwise probabilistic degree of ordinary circuits

The same finite array of random bits is used at every gate. An AND test
is evaluated against the true values of its children in the error analysis.
This allows a union bound without any independence assumption between gates.
-/

namespace PHCC
namespace QueryDegree
open scoped Classical

variable {n : ℕ} {K ι Ω : Type} [Field K] [Fintype ι] [Fintype Ω]

lemma deg_minus {d : ℕ} {f : Bits n → K} (h : Deg d f) :
    Deg d (fun x => 1 - f x) := by
  have hneg := Deg.mul (Deg.const (-1 : K)) h
  rw [zero_add] at hneg
  simpa only [neg_one_mul, sub_eq_add_neg] using
    Deg.add (Deg.mono (Nat.zero_le d) (Deg.const 1)) hneg

private lemma deg_linear {d : ℕ} {f : ι → Bits n → K}
    (h : ∀ i, Deg d (f i)) (t : ι → K) :
    Deg d (fun x => ∑ i, t i * f i x) := by
  suffices ∀ s : Finset ι, Deg d (fun x => ∑ i ∈ s, t i * f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Deg.mono (Nat.zero_le d) (Deg.const (n := n) (0 : K))
  | @insert i s hi ih =>
    have hx := Deg.mul (Deg.const (t i)) (h i)
    rw [zero_add] at hx
    simpa only [Finset.sum_insert hi] using Deg.add hx ih

private lemma deg_product {d : ℕ} {f : ι → Bits n → K}
    (h : ∀ i, Deg d (f i)) :
    Deg (d * Fintype.card ι) (fun x => ∏ i, f i x) := by
  suffices ∀ s : Finset ι, Deg (d * s.card) (fun x => ∏ i ∈ s, f i x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const (n := n) (1 : K)
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.mul_succ, Finset.prod_insert hi]
    rw [Nat.add_comm]
    exact Deg.mul (h i) ih

private lemma deg_power {d : ℕ} {f : Bits n → K} (h : Deg d f) (e : ℕ) :
    Deg (d * e) (fun x => (f x)^e) := by
  induction e with
  | zero => simpa using Deg.const (n := n) (1 : K)
  | succ e ih =>
    simp only [Nat.mul_succ, pow_succ]
    exact Deg.mul ih h

variable [DecidableEq K]

private theorem one_test (p : ℕ) [Fact p.Prime] [CharP K p] (a : K)
    (ha : frobenius K p a = a) : 1 - a ^ (p-1) = if a = 0 then 1 else 0 := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  by_cases hz : a = 0
  · rw [ite_eq_left hz,hz,zero_pow (by omega : p-1 ≠ 0),sub_zero]
  · have he : a ^ (p-1) = 1 := by
      apply mul_right_cancel₀ hz
      rw [pow_sub_one_mul (by omega : p ≠ 0),one_mul,← frobenius_def]
      exact ha
    rw [ite_eq_right hz,he,sub_self]

private theorem mod_test (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    1 - (n : K) ^ (p-1) = ((decide (n % p = 0)).toNat : K) := by
  rw [one_test p _ (map_natCast (frobenius K p) n)]
  simp only [CharP.cast_eq_zero_iff K p n]
  by_cases h : p ∣ n
  · simp [h,Nat.mod_eq_zero_of_dvd h]
  · simp [h,mt Nat.dvd_of_mod_eq_zero h]

noncomputable def miss (v : K) (t : Bool) : ℕ :=
  if v = (t.toNat : K) then 0 else 1

private theorem union_errors (k b : ℕ)
    (hw : Fintype.card ι ≤ 2^b) (A : ι → Ω → K) (f : ι → Bool)
    (he : ∀ i, 2^(k+b+1) * (∑ w, miss (A i w) (f i)) ≤ Fintype.card Ω)
    (bad : Ω → ℕ) (hb : 2^(k+1) * (∑ w, bad w) ≤ Fintype.card Ω)
    (B : Ω → K) (g : Bool)
    (hok : ∀ w, (∀ i, A i w = ((f i).toNat : K)) →
      bad w = 0 → B w = (g.toNat : K)) :
    2^k * (∑ w, miss (B w) g) ≤ Fintype.card Ω := by
  let e (i : ι) (w : Ω) := miss (A i w) (f i)
  have point (w : Ω) : miss (B w) g ≤ bad w + ∑ i, e i w := by
    by_cases hs : (∀ i, A i w = ((f i).toNat : K))
    · by_cases hz : bad w = 0
      · simp [miss, hok w hs hz]
      · unfold miss; split <;> omega
    · obtain ⟨i, hi⟩ := not_forall.mp hs
      have h₀ : e i w = 1 := by simp [e, miss, hi]
      have h₁ : e i w ≤ ∑ j, e j w :=
        Finset.single_le_sum (f := fun j => e j w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      unfold miss; split <;> omega
  have hu : 2^(k+1) * (∑ i, ∑ w, e i w) ≤ Fintype.card Ω := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
    rw [← mul_assoc, ← Nat.pow_add, show b+(k+1)=k+b+1 by omega, Finset.mul_sum]
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at ht
    exact ht.trans (Nat.mul_le_mul_right _ hw)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun w _ => point w)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hh
  have hmm := Nat.mul_le_mul_left (2^k) hh
  rw [Nat.pow_succ, mul_comm _ 2, mul_assoc] at hb hu
  rw [mul_add] at hmm
  omega

theorem mod_gate (p : ℕ) [Fact p.Prime] [CharP K p]
    (k b R : ℕ) (hw : Fintype.card ι ≤ 2^b) (A : ι → Ω → Bits n → K)
    (f : ι → Bits n → Bool) (hr : ∀ i w, Deg R (A i w))
    (he : ∀ i z, 2^(k+b+1) * (∑ w, miss (A i w z) (f i z)) ≤ Fintype.card Ω) :
    ∃ B : Ω → Bits n → K, (∀ w, Deg (R * (p-1)) (B w)) ∧
      ∀ z, 2^k * (∑ w, miss (B w z) (decide ((∑ i, (f i z).toNat) % p = 0)))
        ≤ Fintype.card Ω := by
  let B (w : Ω) (z : Bits n) := 1 - (∑ i, (1:K) * A i w z)^(p-1)
  refine ⟨B, fun w => ?_, fun z => ?_⟩
  · exact deg_minus (deg_power (deg_linear (fun i => hr i w) (fun _ => 1)) _)
  · refine union_errors k b hw (fun i w => A i w z) (fun i => f i z)
      (fun i => he i z) (fun _ => 0) (by simp) (fun w => B w z) _ ?_
    intro w good _
    have hh := mod_test (K := K) p (∑ i, (f i z).toNat)
    simpa only [B, one_mul, good, Nat.cast_sum] using hh

theorem and_gate (p : ℕ) [Fact p.Prime] [CharP K p]
    (k b R : ℕ) (hw : Fintype.card ι ≤ 2^b) (A : ι → Ω → Bits n → K)
    (f : ι → Bits n → Bool) (hr : ∀ i w, Deg R (A i w))
    (he : ∀ i z, 2^(k+b+1) * (∑ w, miss (A i w z) (f i z)) ≤ Fintype.card Ω)
    (t : Ω → Fin (k+1) → ι → K) (ht : ∀ w j i, t w j i = 0 ∨ t w j i = 1)
    (hbad : ∀ x : ι → K, 2^(k+1) * (∑ w, if ((∀ j, (∑ i, t w j i * x i) = 0) ∧
        ¬ ∀ i, x i = 0) then 1 else 0) ≤ Fintype.card Ω) :
    ∃ B : Ω → Bits n → K, (∀ w, Deg (R * (p-1) * (k+1)) (B w)) ∧
      ∀ z, 2^k * (∑ w, miss (B w z) (decide (∀ i, f i z = true)))
        ≤ Fintype.card Ω := by
  let V (z : Bits n) (i : ι) := 1 - ((f i z).toNat : K)
  let S (w : Ω) (j : Fin (k+1)) (z : Bits n) := ∑ i, t w j i * (1 - A i w z)
  let T (w : Ω) (j : Fin (k+1)) (z : Bits n) := 1 - (S w j z)^(p-1)
  let B (w : Ω) (z : Bits n) := ∏ j, T w j z
  refine ⟨B, fun w => ?_, fun z => ?_⟩
  · have hd (j : Fin (k+1)) : Deg (R * (p-1)) (T w j) :=
      deg_minus (deg_power (deg_linear (fun i => deg_minus (hr i w)) (t w j)) _)
    simpa only [Fintype.card_fin] using deg_product hd
  · refine union_errors k b hw (fun i w => A i w z) (fun i => f i z)
      (fun i => he i z) _ (hbad (V z)) (fun w => B w z) _ ?_
    intro w good hcost
    have htst (j : Fin (k+1)) : T w j z =
        if (∑ i, t w j i * V z i) = 0 then 1 else 0 := by
      have hfr : frobenius K p (∑ i, t w j i * V z i) = (∑ i, t w j i * V z i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rcases ht w j i with h|h <;> simp [h, V]
      simpa only [T, S, good, V] using one_test p _ hfr
    by_cases h : ∀ i, f i z = true
    · have hv (i : ι) : V z i = 0 := by simp [V,h]
      simp [B,htst,hv,h]
    · have hv : ¬ ∀ i, V z i = 0 := by
        intro hz
        apply h
        intro i
        have hh := hz i
        cases hh' : f i z <;> simp [V,hh'] at hh ⊢
      have hfail : ¬ ∀ j, (∑ i, t w j i * V z i) = 0 := by
        intro hh
        simp [hv,hh] at hcost
      obtain ⟨j,hj⟩ := not_forall.mp hfail
      have hz : T w j z = 0 := by simp [htst,hj]
      unfold B
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz]
      simp [h]

abbrev Seed (s b : ℕ) := Fin s → Fin (2^b) → Bool

private theorem sim_aux (p : ℕ) [Fact p.Prime] [CharP K p] (b d k s : ℕ)
    {f : Bits n → Bool} (hf : QC p (2^b) d f) (hs : k + d*(b+1) + 1 ≤ s) :
    ∃ A : Seed s b → Bits n → K,
      (∀ w, Deg (((p-1)*s)^d) (A w)) ∧
      ∀ z, 2^k * (∑ w, miss (A w z) (f z)) ≤ Fintype.card (Seed s b) := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hspos : 0 < s := by omega
  have hbase : 0 < (p-1)*s := Nat.mul_pos (by omega) hspos
  induction hf generalizing k with
  | input d i =>
    exact ⟨fun _ z => ((z i).toNat : K),
      fun _ => Deg.mono (Nat.one_le_pow _ _ hbase) (Deg.var i), by simp [miss]⟩
  | const d c =>
    exact ⟨fun _ _ => (c.toNat : K),
      fun _ => Deg.mono (Nat.zero_le _) (Deg.const _), by simp [miss]⟩
  | @neg d f _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A, hr, he⟩ := ih k (by omega)
    refine ⟨fun w z => 1 - A w z,
      fun w => Deg.mono (Nat.pow_le_pow_right hbase (Nat.le_succ d)) (deg_minus (hr w)), ?_⟩
    intro z
    refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)).trans (he z)
    intro w _
    unfold miss
    by_cases hh : A w z = ((f z).toNat : K)
    · cases h' : f z <;> simp [hh, h']
    · rw [ite_eq_right hh]; split <;> omega
  | @pad d f _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A, hr, he⟩ := ih k (by omega)
    exact ⟨A, fun w => Deg.mono (Nat.pow_le_pow_right hbase (Nat.le_succ d)) (hr w), he⟩
  | @modp d ι _ hw _ f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using fun i => ih i (k+b+1) (by omega)
    obtain ⟨B, hB, eB⟩ := mod_gate p k b _ hw A f hr he
    refine ⟨B, fun w => Deg.mono ?_ (hB w), eB⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ hspos
  | @conj d ι _ hw f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using fun i => ih i (k+b+1) (by omega)
    obtain ⟨t, ht, hbad⟩ := mask_bad (K := K) hw (by omega : k+1 ≤ s)
    obtain ⟨B, hB, eB⟩ := and_gate p k b _ hw A f hr he t ht hbad
    refine ⟨B, fun w => Deg.mono ?_ (hB w), eB⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

end QueryDegree

open Filter

/-- Finite, pointwise Razborov–Smolensky simulation over the prime field.
The width bound is 2^b and the error bound is 2^(-k). -/
theorem qc_degree {p n b d : ℕ} (hp : p.Prime) (k : ℕ) {f : Bits n → Bool}
    (hf : QC p (2^b) d f) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, Deg (((p-1)*(k+d*(b+1)+1))^d) (P w)) ∧
      ∀ z, 2^k * (∑ w, if P w z = ((f z).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hA, he⟩ := QueryDegree.sim_aux (K := ZMod p) p b d k _ hf le_rfl
  exact ⟨QueryDegree.Seed (k+d*(b+1)+1) b, inferInstance, inferInstance, A, hA, he⟩

/-- A constant-depth, quasipolynomial-size ordinary circuit family with MOD p
gates has polylogarithmic pointwise probabilistic degree in characteristic p. -/
theorem qc_to_pldegree {p : ℕ} (hp : p.Prime) (F : ℕ → ℕ → Bool)
    (b : ℕ → ℕ) (hb : PL b) (d : ℕ)
    (hc : ∀ᶠ n in atTop, QC p (2^(b n)) d (queryLift (F n) n)) :
    PLDegree p F := by
  have hdeg : PL (fun n => ((p-1)*(2+d*(b n+1)+1))^d) :=
    ((PL.const (p-1)).mul (((PL.const 2).add
      ((PL.const d).mul (hb.add (PL.const 1)))).add (PL.const 1))).pow d
  refine ⟨_, hdeg, ?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := qc_degree hp 2 hn
  exact ⟨Ω, hΩ, hne, P, hP, fun z =>
    (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans (he z)⟩

end PHCC

end PartQueryDegree


/-! ## DegreeCriterion -/
section PartDegreeCriterion

namespace PHCC
open Filter
variable {X Y : Type} [Fintype X] {p s : ℕ} {g : X → Y → Bool}

theorem degree_of_query_at (hp : p.Prime) {N : ℕ → ℕ} {F : ℕ → ℕ → Bool}
    (h : AtQuery N F p) : AtDegree N F p := by
  obtain ⟨d,b,hb,hc⟩ := h
  have hdeg : PL (fun n => ((p-1)*(2+d*(b n+1)+1))^d) :=
    ((PL.const (p-1)).mul (((PL.const 2).add
      ((PL.const d).mul (hb.add (PL.const 1)))).add (PL.const 1))).pow d
  refine ⟨_, hdeg, ?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := qc_degree hp 2 hn
  exact ⟨Ω, hΩ, hne, P, hP, fun z =>
    (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans (he z)⟩

theorem degree_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) :
    QRect p g F ↔ ∀ r < s, AtDegree (partLength s r) (partProfile F s r) p := by
  rw [modular_classification hg hs hx hp geo, interleave hs hp F]
  have hN (r n : ℕ) : partLength s r n ≤ n :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  exact ⟨fun h r hr => degree_of_query_at hp (query_of_period_at hp (hN r) (h r hr)),
    fun h r hr => degree_necessary_at hp geo (hN r) (h r hr)⟩

theorem ordinary_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) :
    QRect p g F ↔ ∀ r < s, AtQuery (partLength s r) (partProfile F s r) p := by
  have hN (r n : ℕ) : partLength s r n ≤ n :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  constructor
  · rw [modular_classification hg hs hx hp geo, interleave hs hp F]
    exact fun h r hr => query_of_period_at hp (hN r) (h r hr)
  · exact fun h => (degree_classification hg hs hx hp geo F).mpr
      (fun r hr => degree_of_query_at hp (h r hr))

theorem and_degree_iff (hp : p.Prime) (geo : Geometry p) (F : ℕ → ℕ → Bool) :
    QRect p Bool.and F ↔ PLDegree p F := by
  constructor
  · intro h
    obtain ⟨d,b,hb,hc⟩ := (query_mod_lifting hp geo).mpr h
    exact qc_to_pldegree hp F b hb d hc
  · intro h
    exact (modular_classification and_dep (.inl rfl) and_type hp geo F).mpr
      (degree_necessary hp geo h)

theorem two_prime_criterion (geo2 : Geometry 2) (geo3 : Geometry 3) (F : ℕ → ℕ → Bool) :
    intersection F ∈ PHcc ↔ PLDegree 2 F ∧ PLDegree 3 F := by
  constructor
  · intro h
    exact ⟨(and_degree_iff Nat.prime_two geo2 F).mp (allow_mod 2 h),
      (and_degree_iff Nat.prime_three geo3 F).mp (allow_mod 3 h)⟩
  · rintro ⟨h2,h3⟩
    exact (intersection_iff geo2 geo3 F).mpr (intersect_periods (by decide)
      (degree_necessary Nat.prime_two geo2 h2) (degree_necessary Nat.prime_three geo3 h3))

end PHCC

end PartDegreeCriterion


/-! ## PolyMod -/
section PartPolyMod

/-! The polynomial-size normal form for modular rectangle circuits. -/
namespace PHCC
open Filter

/-- The zero residue test on intersections of two n-bit inputs. -/
def ZPred (q n : ℕ) (x y : Bits n) : Bool := decide (bitOverlap x y % q = 0)

/-- The modulus may vary with n. Depth and the polynomial exponent are uniform. -/
def PolyZ (p : ℕ) (q : ℕ → ℕ) : Prop :=
  ∃ d C : ℕ, ∀ᶠ n in atTop, RC p ((n+2)^C) d (ZPred (q n) n)

/-- Central periodicity together with a polynomial-size intersection
counting circuit for the same prime power on the full input length. -/
def PolyNormal (F : ℕ → ℕ → Bool) (s p : ℕ) : Prop :=
  ∃ u a : ℕ → ℕ, PL u ∧ PL (fun n => p^(a n)) ∧
    (∀ᶠ n in atTop, Central (F n) n (u n) (s*p^(a n))) ∧ PolyZ p (fun n => p^(a n))

end PHCC

end PartPolyMod


/-! ## Blocks -/
section PartBlocks

/-!
# Block reductions for modular intersection counts

Partition an arbitrary input among a bounded number of smaller blocks.
One gate checks a tuple of proposed residues and a disjunction accepts
the tuples with the requested total. Padding the unused coordinates with
ones lets a zero-residue circuit test any residue of a shorter input.
-/
namespace PHCC
open Finset

private theorem mod_sum_terms {ι : Type} (S : Finset ι) (f : ι → ℕ) (q : ℕ) :
    (∑ i ∈ S, f i) % q = (∑ i ∈ S, f i % q) % q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, Nat.add_mod, ih, Nat.add_mod_mod]

/-- Sum the residues supplied by a bounded number of circuits. -/
theorem residue_sum_fintype {ι A B : Type} [Fintype ι] {q p W d : ℕ}
    (f : ι → A → B → ℕ) (hq : 0 < q) (hk : Fintype.card ι ≤ W)
    (hw : q^(Fintype.card ι) ≤ W)
    (h : ∀ i r, RC p W d (fun x y => decide (f i x y % q = r % q))) (r : ℕ) :
    RC p W (d+4) (fun x y => decide ((∑ i, f i x y) % q = r % q)) := by
  classical
  let T := {t : ι → Fin q // (∑ i, (t i).val) % q = r % q}
  have hT : Fintype.card T ≤ W := by
    unfold T
    refine (Fintype.card_subtype_le _).trans ?_
    simpa only [Fintype.card_fun, Fintype.card_fin] using hw
  let g := fun (t : T) (x : A) (y : B) =>
    decide (∀ i, decide (f i x y % q = (t.val i).val % q) = true)
  have hg : ∀ t, RC p W (d+1) (g t) :=
    fun t => RC.conj hk (fun i x y => decide (f i x y % q = (t.val i).val % q))
      (fun i => h i (t.val i).val)
  have hc := Upper.anyOf hT g hg
  convert hc using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [g, decide_eq_true_eq]
  constructor
  · intro hxy
    have hs := mod_sum_terms univ (fun i => f i x y) q
    refine ⟨⟨fun i => ⟨_, Nat.mod_lt (f i x y) hq⟩, hs.symm.trans hxy⟩, ?_⟩
    exact fun i => (Nat.mod_mod (f i x y) q).symm
  · rintro ⟨t, ht⟩
    rw [mod_sum_terms univ (fun i => f i x y) q, ← t.property]
    have he : (∑ i, f i x y % q) = ∑ i, (t.val i).val :=
      sum_congr rfl fun i _ => (ht i).trans (Nat.mod_eq_of_lt (t.val i).isLt)
    rw [he]

theorem residue_sum {A B : Type} {K q p W d : ℕ} (f : Fin K → A → B → ℕ)
    (hq : 0 < q) (hk : K ≤ W) (hw : q^K ≤ W)
    (h : ∀ i r, RC p W d (fun x y => decide (f i x y % q = r % q))) (r : ℕ) :
    RC p W (d+4) (fun x y => decide ((∑ i, f i x y) % q = r % q)) :=
  residue_sum_fintype f hq (by simpa using hk) (by simpa using hw) h r

/-- Extend both strings by zero along an arbitrary embedding. -/
private theorem overlap_extend {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (x y : ι → Bool) :
    (∑ i, (x i && y i).toNat) =
    ∑ j, (Function.extend e x (fun _ => false) j &&
      Function.extend e y (fun _ => false) j).toNat := by
  apply Fintype.sum_of_injective e e.injective
  · intro j hj
    rw [Function.extend_apply' x _ j hj]
    rfl
  · intro i
    rw [e.injective.extend_apply, e.injective.extend_apply]

/-- Block reduction with arbitrary number, length and padding of blocks. -/
theorem expand_blocks {n m q p W d K : ℕ} (hq : 0 < q) (hn : n ≤ K*m)
    (hk : K ≤ W) (hw : q^K ≤ W)
    (h : ∀ r : ℕ, RC p W d (fun x y : Bits m => decide (bitOverlap x y % q = r % q)))
    (r : ℕ) :
    RC p W (d+4) (fun x y : Bits n => decide (bitOverlap x y % q = r % q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin K × Fin m) by simpa using hn)
  let block := fun (i : Fin K) (x : Bits n) (j : Fin m) =>
    Function.extend e x (fun _ => false) (i,j)
  let f := fun (i : Fin K) (x y : Bits n) => bitOverlap (block i x) (block i y)
  have hf : ∀ i s, RC p W d (fun x y => decide (f i x y % q = s % q)) :=
    fun i s => (h s).pull (block i) (block i)
  have hc := residue_sum f hq hk hw hf r
  convert hc using 1
  funext x y
  have he := overlap_extend e x y
  rw [Fintype.sum_prod_type] at he
  change bitOverlap x y = (∑ i, f i x y) at he
  rw [he]

private theorem offset {q : ℕ} (hq : 0 < q) (w r : ℕ) :
    (w + (q - r % q)) % q = 0 ↔ w % q = r % q := by
  have h : r % q + (q - r % q) = q := Nat.add_sub_of_le (Nat.mod_lt _ hq).le
  trans (w + (q - r % q) ≡ r % q + (q - r % q) [MOD q])
  · unfold Nat.ModEq
    rw [h, Nat.mod_self]
  · constructor
    · intro hw
      have he := Nat.ModEq.add_right_cancel' (q - r % q) hw
      simpa only [Nat.ModEq, Nat.mod_mod] using he
    · intro hw
      apply Nat.ModEq.add_right
      simpa only [Nat.ModEq, Nat.mod_mod] using hw

/-- Reserve q positions for the padding and keep the remaining pairs. -/
private theorem padded_residue {n m q p W d : ℕ} (hq : 0 < q) (hm : m+q ≤ n)
    (h : RC p W d (ZPred q n)) (r : ℕ) :
    RC p W d (fun x y : Bits m => decide (bitOverlap x y % q = r % q)) := by
  let b := q - r % q
  have hb : m+b ≤ n := by unfold b; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m ⊕ Fin b) ≤ Fintype.card (Fin n) by simpa using hb)
  let aug := fun x : Bits m => Sum.elim x (fun _ : Fin b => true)
  let pad := fun x : Bits m => Function.extend e (aug x) (fun _ => false)
  have he : ∀ x y, bitOverlap (pad x) (pad y) = bitOverlap x y + b := by
    intro x y
    have hh := overlap_extend e (aug x) (aug y)
    rw [Fintype.sum_sum_type] at hh
    unfold bitOverlap pad
    rw [← hh]
    simp [aug]
  have hc := h.pull pad pad
  convert hc using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [ZPred, he, decide_eq_true_eq]
  exact (offset hq _ r).symm

/-- Two blocks of size n-q suffice when q ≤ n/2. The construction
adds four layers, padded to the uniform bound d+5. -/
theorem z_residues {n q p W d : ℕ} (hq : 0 < q) (hqn : 2*q ≤ n)
    (hw : (n+2)^2 ≤ W) (h : RC p W d (ZPred q n)) (r : ℕ) :
    RC p W (d+5) (fun x y : Bits n => decide (bitOverlap x y % q = r % q)) := by
  have h2 : 2 ≤ W := (by nlinarith : 2 ≤ (n+2)^2).trans hw
  have hq' : q^2 ≤ W := (Nat.pow_le_pow_left (by omega : q ≤ n+2) 2).trans hw
  exact RC.pad (expand_blocks (m := n-q) hq (by omega) h2 hq'
    (padded_residue hq (by omega) h) r)

end PHCC

end PartBlocks


/-! ## PolySufficient -/
section PartPolySufficient

namespace PHCC
open Finset Filter
open scoped Classical

namespace PolySufficient

variable {X Y A B ι : Type} {n u p W d q s : ℕ}

/-- A function of a constant number of bounded integer statistics can be
looked up by enumerating the possible tuples of their values. -/
private theorem lookup [Fintype ι] (T : ι → A → B → ℕ) (G : A → B → Bool)
    (hW : 2 ≤ W) (hi : Fintype.card ι ≤ W) (hc : q ^ Fintype.card ι ≤ W)
    (hb : ∀ i x y, T i x y < q)
    (ht : ∀ i r, RC p W d (fun x y => decide (T i x y = r)))
    (hs : ∀ x y x' y', (∀ i, T i x y = T i x' y') → G x y = G x' y') :
    RC p W (d+5) G := by
  let accept (v : ι → Fin q) := decide (∃ x y, G x y = true ∧ ∀ i, T i x y = (v i).val)
  let row (v : ι → Fin q) (x : A) (y : B) :=
    decide (∀ i, decide (T i x y = (v i).val) = true) && accept v
  have hrow (v : ι → Fin q) : RC p W (d+2) (row v) :=
    Upper.both hW
      (RC.conj hi (fun i x y => decide (T i x y = (v i).val)) (fun i => ht i _))
      (Upper.constant (accept v))
  have h := Upper.anyOf (by simpa [Fintype.card_fun] using hc :
    Fintype.card (ι → Fin q) ≤ W) row hrow
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [row, accept, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · exact fun hx => ⟨fun i => ⟨_,hb i x y⟩,fun _ => rfl,x,y,hx,fun _ => rfl⟩
  · rintro ⟨v,hv,x',y',hG,hv'⟩
    exact (hs x y x' y' (fun i => (hv i).trans (hv' i).symm)).trans hG

private theorem residue_eq (w : A → B → ℕ) (hq : 0 < q)
    (h : ∀ r, RC p W d (fun x y => decide (w x y % q = r % q))) (r : ℕ) :
    RC p W d (fun x y => decide (w x y % q = r)) := by
  by_cases hr : r < q
  · simpa only [Nat.mod_eq_of_lt hr] using h r
  · convert Upper.constant (p := p) (W := W) (d := d) (A := A) (B := B) false using 1
    funext x y
    simp [ne_of_lt (lt_of_lt_of_le (Nat.mod_lt (w x y) hq) (le_of_not_gt hr))]

/-- The row of the gadget table partitions its one-entries into disjoint
rectangles, so a sum of intersection sizes gives the exact weight. -/
private theorem row_decomp [Fintype X] (g : X → Y → Bool)
    (x : Fin n → X) (y : Fin n → Y) :
    gadgetWeight g x y = ∑ a : X,
      bitOverlap (fun i => decide (x i = a)) (fun i => g a (y i)) := by
  unfold gadgetWeight bitOverlap
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (x i)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private theorem row_lookup [Fintype X] (g : X → Y → Bool) (H : ℕ → Bool)
    (hq : 0 < q) (hW : 2 ≤ W) (hx : Fintype.card X ≤ W)
    (hc : q ^ Fintype.card X ≤ W)
    (hz : ∀ r : ℕ, RC p W d (fun x y : Bits n => decide (bitOverlap x y % q = r % q))) :
    RC p W (d+5) (fun (x : Fin n → X) (y : Fin n → Y) => H (gadgetWeight g x y % q)) := by
  let T (a : X) (x : Fin n → X) (y : Fin n → Y) :=
    bitOverlap (fun i => decide (x i = a)) (fun i => g a (y i)) % q
  refine lookup T _ hW hx hc (fun _ _ _ => Nat.mod_lt _ hq) ?_ ?_
  · intro a r
    exact (residue_eq bitOverlap hq hz r).pull
      (fun (x : Fin n → X) i => decide (x i = a)) (fun (y : Fin n → Y) i => g a (y i))
  · intro x y x' y' he
    rw [row_decomp g x y, row_decomp g x' y', sum_nat_mod,
      sum_nat_mod (f := fun a => bitOverlap (fun i => decide (x' i = a)) (fun i => g a (y' i)))]
    exact congrArg (fun v => H (v % q)) (sum_congr rfl (fun i _ => he i))

private theorem xor_id (a b : Bits n) :
    (∑ i, (a i ^^ b i).toNat) + 2 * bitOverlap a b =
       (∑ i, (a i).toNat) + (∑ i, (b i).toNat) := by
  rw [bitOverlap, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by cases a i <;> cases b i <;> decide)

/-- For XOR, local weights modulo 2q and intersection size modulo q suffice.
The identity with twice the intersection also works when q is even. -/
private theorem xor_lookup (g : X → Y → Bool) (hg : IsXorGadget g) (H : ℕ → Bool)
    (hq : 0 < q) (hW : 2 ≤ W) (hc : (2*q)^2 ≤ W) (hd : 3 ≤ d)
    (hz : ∀ r : ℕ, RC p W d (fun x y : Bits n => decide (bitOverlap x y % q = r % q))) :
    RC p W (d+5) (fun (x : Fin n → X) (y : Fin n → Y) =>
      H (gadgetWeight g x y % (2*q))) := by
  obtain ⟨a,b,hg⟩ := hg
  let A (x : Fin n → X) := fun i => a (x i)
  let B (y : Fin n → Y) := fun i => b (y i)
  let wt (z : Bits n) := ∑ i, (z i).toNat
  let T (i : Bool) (x : Fin n → X) (y : Fin n → Y) :=
    if i then (wt (A x) + wt (B y)) % (2*q) else bitOverlap (A x) (B y) % q
  have h2 : 0 < 2*q := by omega
  refine lookup (q := 2*q) T _ hW (by simpa using hW) (by simpa using hc) ?_ ?_ ?_
  · intro i x y
    cases i
    · exact lt_of_lt_of_le (Nat.mod_lt _ hq) (by omega)
    · exact Nat.mod_lt _ h2
  · intro i r
    cases i
    · exact (residue_eq bitOverlap hq hz r).pull A B
    · have hw : Fintype.card (Fin (2*q)) ≤ W := by
        rw [Fintype.card_fin]
        exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hc
      have h := Upper.localMessage (p := p) hw (fun x => ⟨wt (A x) % (2*q), Nat.mod_lt _ h2⟩)
        (fun j y => decide ((j.val + wt (B y)) % (2*q) = r))
      simpa only [T,ite_true,Nat.mod_add_mod] using Upper.up h hd
  · intro x y x' y' he
    have hu : bitOverlap (A x) (B y) ≡ bitOverlap (A x') (B y') [MOD q] := he false
    have hv : wt (A x) + wt (B y) ≡ wt (A x') + wt (B y') [MOD 2*q] := he true
    unfold wt at hv
    rw [← xor_id, ← xor_id] at hv
    have heq := Nat.ModEq.add_right_cancel (hu.mul_left' 2) hv
    simp only [gadgetWeight,hg]
    exact congrArg H heq

/-- Propagate a central period over arbitrary nonnegative multiples. -/
private theorem center_forward {F : ℕ → Bool} (hc : Central F n u q)
    {i j : ℕ} (hi : u ≤ i) (hj : j + u ≤ n) (hle : i ≤ j)
    (hm : i ≡ j [MOD q]) : F i = F j := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hle).mp hm
  have h : j = i + q*k := by omega
  rw [h] at hj ⊢
  clear hk h hm hle
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc] at hj ⊢
    exact (ih (by omega)).trans (hc _ (by omega) hj)

/-- Each residue occurring in the central interval has one well-defined value. -/
private theorem center_table {F : ℕ → Bool} (hc : Central F n u q) :
    ∃ H : ℕ → Bool, ∀ i, u ≤ i → i + u ≤ n → F i = H (i % q) := by
  refine ⟨fun r => decide (∃ j, u ≤ j ∧ j+u ≤ n ∧ j % q = r ∧ F j = true), ?_⟩
  intro i hi hi'
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · exact fun h => ⟨i,hi,hi',rfl,h⟩
  · rintro ⟨j,hj,hj',he,hF⟩
    apply Eq.trans _ hF
    rcases le_total i j with hij | hji
    · exact center_forward hc hi hj' hij he.symm
    · exact (center_forward hc hj hi' hji he).symm

/-- Replace the middle by a fixed bit while preserving both tails. -/
private def tail (F : ℕ → ℕ → Bool) (u : ℕ → ℕ) (b : Bool) (n i : ℕ) :=
  if u n ≤ i ∧ i + u n ≤ n then b else F n i

private theorem tail_circuit [Fintype X] (g : X → Y → Bool)
    (F : ℕ → ℕ → Bool) (u : ℕ → ℕ) (hu : PL u) (b : Bool) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ W, 2*n+2 ≤ W → RC 0 W D (Lift g (tail F u b n) n) := by
  apply poly_upper_linear g (tail F u b) (s := 1) (Or.inl rfl) (by omega) u hu
  refine Eventually.of_forall fun n j h₁ h₂ => ?_
  simp [tail,h₁,show j+u n ≤ n by omega, show u n ≤ j+1 by omega,h₂]

private theorem paste (g : X → Y → Bool) (F : ℕ → ℕ → Bool) (u : ℕ → ℕ)
    (H : ℕ → Bool) (hH : ∀ i, u n ≤ i → i+u n ≤ n → F n i = H (i % q))
    (hW : 2 ≤ W) (h₀ : RC p W d (Lift g (tail F u false n) n))
    (h₁ : RC p W d (Lift g (tail F u true n) n))
    (hm : RC p W d (fun (x : Fin n → X) (y : Fin n → Y) =>
      H (gadgetWeight g x y % q))) :
    RC p W (d+4) (Lift g (F n) n) := by
  have h := RC.neg (Upper.both hW (RC.neg (RC.pad h₀)) (RC.neg (Upper.both hW h₁ hm)))
  convert h using 1
  funext x y
  simp only [Lift,tail]
  by_cases hc : u n ≤ gadgetWeight g x y ∧ gadgetWeight g x y + u n ≤ n
  · simp [hc,hH _ hc.1 hc.2]
  · rw [ite_eq_right hc,ite_eq_right hc]
    cases F n (gadgetWeight g x y) <;> simp

/-- Given all residue tests for intersections, lift an arbitrary central
table for either kind of gadget. -/
private theorem middle [Fintype X] (g : X → Y → Bool) (H : ℕ → Bool)
    (hs : s = 1 ∨ s = 2) (hg : s = 2 → IsXorGadget g)
    (hq : 0 < q) (hW : 2 ≤ W) (hx : Fintype.card X ≤ W)
    (hc : q ^ Fintype.card X ≤ W) (hw : (2*q)^2 ≤ W) (hd : 3 ≤ d)
    (hz : ∀ r : ℕ, RC p W d (fun x y : Bits n => decide (bitOverlap x y % q = r % q))) :
    RC p W (d+5) (fun (x : Fin n → X) (y : Fin n → Y) =>
      H (gadgetWeight g x y % (s*q))) := by
  rcases hs with rfl | rfl
  · rw [one_mul]
    exact row_lookup g H hq hW hx hc hz
  · exact xor_lookup g (hg rfl) H hq hW hw hd hz

end PolySufficient

open PolySufficient

/-- Sufficiency in the polynomial-size modular normal form. The zero
residue family is only required at the same input lengths and moduli. -/
theorem poly_mod_sufficient {X Y : Type} [Fintype X] {g : X → Y → Bool}
    {F : ℕ → ℕ → Bool} {s p : ℕ} (hs : s = 1 ∨ s = 2)
    (hx : s = 2 → IsXorGadget g) (hp : p.Prime)
    (h : PolyNormal F s p) : PolyRect p g F := by
  obtain ⟨u,a,hu,hq,hc,d,C,hz⟩ := h
  obtain ⟨D₀,h₀⟩ := tail_circuit g F u hu false
  obtain ⟨D₁,h₁⟩ := tail_circuit g F u hu true
  let D := D₀+D₁+d+10
  let E := C + Fintype.card X + 2
  refine ⟨D+4,E,?_⟩
  filter_upwards [h₀,h₁,hc,hz,((PL.const 2).mul hq).small,
    eventually_ge_atTop (Fintype.card X)] with n h₀n h₁n hcn hzn hqn hX
  let W := (n+2)^E
  let q := p^(a n)
  have hqpos : 0 < q := pow_pos hp.pos _
  have hsmall : 2*q ≤ n := hqn
  have hw : (n+2)^2 ≤ W := Nat.pow_le_pow_right (by omega) (by unfold E; omega)
  have hw' : 2*n+2 ≤ W := (show 2*n+2 ≤ (n+2)^2 by nlinarith).trans hw
  have hr : (n+2)^C ≤ W := Nat.pow_le_pow_right (by omega) (by unfold E; omega)
  have htable : q ^ Fintype.card X ≤ W :=
    (Nat.pow_le_pow_left (show q ≤ n+2 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by unfold E; omega))
  have hxor : (2*q)^2 ≤ W := (Nat.pow_le_pow_left (by omega) _).trans hw
  obtain ⟨H,hH⟩ := center_table hcn
  have hmid := PolySufficient.middle g H hs hx hqpos (by omega : 2 ≤ W) (by omega)
    htable hxor (by omega : 3 ≤ d+5) (z_residues hqpos hsmall hw (hzn.widen hr))
  refine paste (p := p) (d := D) g F u H hH (by omega : 2 ≤ W) ?_ ?_ ?_
  · exact Upper.up (h₀n W hw').allow (by unfold D; omega)
  · exact Upper.up (h₁n W hw').allow (by unfold D; omega)
  · exact Upper.up hmid (by unfold D; omega)

end PHCC

end PartPolySufficient


/-! ## PolyNecessary -/
section PartPolyNecessary

/-!
# Recovering the minimal prime-power residue from a polynomial-size lift

An equality of two strings of shifted answers forces their displacement to be
a period. Taking the gcd with the original period shows that the two overlap
counts are congruent modulo the minimal prime power. The shifted tests run
in parallel, so the reduction preserves polynomial size at fixed depth.
-/

namespace PHCC
open Filter

namespace PolyNecessary

variable {n u p s a m P W d : ℕ} {F : ℕ → Bool}

private theorem oriented (e : Bool) (hc : Central F n u P) :
    Central (orient F n e) n u P := by
  cases e with
  | false => exact hc
  | true =>
    intro j hj hj'
    have h := hc (n-(j+P)) (by omega) (by omega)
    simp only [orient, ite_true, show n - (j+P) + P = n - j by omega] at h ⊢
    exact h.symm

private theorem eq_center (hc : Central F n u P) {i j : ℕ}
    (hi : u ≤ i) (hi' : i + u ≤ n) (hj : u ≤ j) (hj' : j + u ≤ n)
    (he : i ≡ j [MOD P]) : F i = F j := by
  have aux (w z : ℕ) (hw : u ≤ w) (hz : z + u ≤ n) (hle : w ≤ z)
      (hm : w ≡ z [MOD P]) : F w = F z := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hle).mp hm
    have heq : z = w + P * k := by omega
    rw [heq] at hz ⊢
    clear heq hk hm hle
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc] at hz ⊢
      exact (ih (by omega)).trans (hc _ (by omega) hz)
  rcases le_total i j with h | h
  · exact aux i j hi hj' h he
  · exact (aux j i hj hi' h he.symm).symm

/-- Minimality forces the multiplier of every other short period to be a
multiple of the selected prime power. -/
private theorem period_dvd (hp : p.Prime) (hs : 0 < s)
    (hc : Central F n u (s*p^a)) (hmin : ∀ b, Central F n u (s*p^b) → a ≤ b)
    {r : ℕ} (hr : Central F n u (s*r))
    (hlen : u + s*p^a + s*r + u ≤ n) : p^a ∣ r := by
  by_cases hr0 : r = 0
  · simp [hr0]
  let g := Nat.gcd (p^a) r
  have hq : 0 < p^a := pow_pos hp.pos _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left r hq
  have hgq : g ∣ p^a := Nat.gcd_dvd_left _ _
  have hgr : g ∣ r := Nat.gcd_dvd_right _ _
  have ha : s*g*(p^a/g) = s*p^a := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hgq]
  have hb : s*g*(r/g) = s*r := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hgr]
  have hgc : Central F n u (s*g) := by
    intro j hj hj'
    apply coprime_periods F u (n-u) (s*g) (p^a/g) (r/g) (Nat.mul_pos hs hg)
      (Nat.div_pos (Nat.le_of_dvd hq hgq) hg)
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hgr) hg)
      (Nat.coprime_div_gcd_div_gcd hg) _ _ _ j hj (by omega)
    · rw [Nat.mul_add, ha, hb]; omega
    · rw [ha]; intro k hk hk'; exact hc k hk (by omega)
    · rw [hb]; intro k hk hk'; exact hr k hk (by omega)
  obtain ⟨b, hba, hgb⟩ := (Nat.dvd_prime_pow hp).mp hgq
  rw [hgb] at hgc hgr
  have he := Nat.le_antisymm (hmin b hgc) hba
  exact he.symm ▸ hgr

/-- Pick a representative of i modulo P in the interval starting at B. -/
private theorem representative (hP : 0 < P) (i B : ℕ) :
    ∃ j : ℕ, B ≤ j ∧ j < B + 2*P ∧ j ≡ i [MOD P] := by
  refine ⟨P*(B/P+1) + i%P, ?_, ?_, ?_⟩
  · rw [Nat.mul_succ]
    have := Nat.mod_add_div B P
    have := Nat.mod_lt B hP
    omega
  · rw [Nat.mul_succ]
    have := Nat.mul_div_le B P
    have := Nat.mod_lt i hP
    omega
  · simp only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]

private theorem collision (hp : p.Prime) (hs : s = 1 ∨ s = 2)
    (hc : Central F n u (s*p^a)) (hmin : ∀ b, Central F n u (s*p^b) → a ≤ b)
    (hu : u ≤ m) (hq : 2*(s*p^a) ≤ m) (hn : 10*m ≤ n)
    {w v : ℕ} (hw : w ≤ m) (hv : v ≤ m) (hle : w ≤ v)
    (he : ∀ j : Fin (2*(s*p^a)), F (m+j.val+s*w) = F (m+j.val+s*v)) :
    w ≡ v [MOD p^a] := by
  have sw : s*w ≤ 2*m := Nat.mul_le_mul (by omega) hw
  have sv : s*v ≤ 2*m := Nat.mul_le_mul (by omega) hv
  have sd : s*(v-w) = s*v - s*w := Nat.mul_sub _ _ _
  have hs' : 0 < s := by omega
  have hP := Nat.mul_pos hs' (pow_pos hp.pos a)
  apply (Nat.modEq_iff_dvd' hle).mpr
  apply period_dvd hp hs' hc hmin _ (by omega)
  intro i hi hi'
  obtain ⟨j, hj, hj', hji⟩ := representative hP i (m+s*w)
  let z : Fin (2*(s*p^a)) := ⟨j-(m+s*w), by omega⟩
  have hz : m+z.val+s*w = j := by dsimp [z]; omega
  have hz' : m+z.val+s*v = j+s*(v-w) := by
    have := Nat.mul_le_mul_left s hle
    omega
  have hh := he z
  rw [hz, hz'] at hh
  exact (eq_center hc hi (by omega) (by omega) (by omega) hji.symm).trans
    (hh.trans (eq_center hc (by omega) (by omega) (by omega) hi'
      (hji.add_right (s*(v-w)))))

/-- An equality test on the entire shifted word is a residue test. -/
private theorem test_iff (hp : p.Prime) (hs : s = 1 ∨ s = 2)
    (hc : Central F n u (s*p^a)) (hmin : ∀ b, Central F n u (s*p^b) → a ≤ b)
    (hu : u ≤ m) (hq : 2*(s*p^a) ≤ m) (hn : 10*m ≤ n)
    {w v : ℕ} (hw : w ≤ m) (hv : v ≤ m) :
    w ≡ v [MOD p^a] ↔
      ∀ j : Fin (2*(s*p^a)), F (m+j.val+s*w) = F (m+j.val+s*v) := by
  constructor
  · intro he j
    have sw : s*w ≤ 2*m := Nat.mul_le_mul (by omega) hw
    have sv : s*v ≤ 2*m := Nat.mul_le_mul (by omega) hv
    exact eq_center hc (by omega) (by omega) (by omega) (by omega)
      ((he.mul_left' s).add_left (m+j.val))
  · intro he
    rcases le_total w v with h | h
    · exact collision hp hs hc hmin hu hq hn hw hv h he
    · exact (collision hp hs hc hmin hu hq hn hv hw h (fun j => (he j).symm)).symm

private theorem block_test {X Y : Type} {g : X → Y → Bool}
    (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime)
    (hc : Central F n u (s*p^a)) (hmin : ∀ b, Central F n u (s*p^b) → a ≤ b)
    (hu : u ≤ m) (hq : 2*(s*p^a) ≤ m) (hn : 10*m ≤ n) (hw : m ≤ W)
    (h : RC p W d (Lift g F n)) (r : ℕ) :
    RC p W (d+2) (fun x y : Bits m => decide (bitOverlap x y % p^a = r % p^a)) := by
  obtain ⟨e,he⟩ := padded_circuits (m := m) hg hs hx h
  let G := orient F n e
  let t := r % p^a
  have ht : t ≤ m := by
    have h1 := Nat.mod_lt r (pow_pos hp.pos a)
    have h2 : p^a ≤ s*p^a := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.le.trans (h2.trans (by omega))
  have hm : ∀ b, Central G n u (s*p^b) → a ≤ b :=
    fun b hb => hmin b (undo_orient hb)
  have hc' := oriented e hc
  have hw' : Fintype.card (Fin (2*(s*p^a))) ≤ W := by rw [Fintype.card_fin]; omega
  have H := RC.conj hw'
    (fun j (x y : Bits m) =>
      decide (G (m+j.val+s*bitOverlap x y) = G (m+j.val+s*t)))
    (fun j => Upper.test (he (m+j.val) (by omega) (by omega)) _)
  convert H using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have htst := test_iff hp hs hc' hm hu hq hn (overlap_le x y) ht
  simpa only [Nat.ModEq, t, Nat.mod_mod, G] using htst

private theorem minimize (F : ℕ → Bool) (n u s p b : ℕ) :
    ∃ a ≤ b, Central F n u (s*p^b) →
      Central F n u (s*p^a) ∧ ∀ c, Central F n u (s*p^c) → a ≤ c := by
  classical
  by_cases h : Central F n u (s*p^b)
  · have he : ∃ c, Central F n u (s*p^c) := ⟨b,h⟩
    exact ⟨Nat.find he, Nat.find_min' he h, fun _ =>
      ⟨Nat.find_spec he, fun _ => Nat.find_min' he⟩⟩
  · exact ⟨b, le_rfl, fun hb => (h hb).elim⟩

end PolyNecessary

variable {X Y : Type} {g : X → Y → Bool} {F : ℕ → ℕ → Bool} {s p : ℕ}

/-- For any supplied polylogarithmic trim and period, take the least
working prime power for that same trim. This part needs no geometric input. -/
theorem poly_mod_at_trim (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime)
    (h : PolyRect p g F) {u b : ℕ → ℕ} (hu : PL u) (hb : PL (fun n => p^(b n)))
    (hper : ∀ᶠ n in atTop, Central (F n) n (u n) (s*p^(b n))) :
    ∃ a : ℕ → ℕ, PL (fun n => p^(a n)) ∧
      (∀ᶠ n in atTop, Central (F n) n (u n) (s*p^(a n)) ∧
        ∀ c, Central (F n) n (u n) (s*p^c) → a n ≤ c) ∧
      PolyZ p (fun n => p^(a n)) := by
  choose a ha using fun n => PolyNecessary.minimize (F n) n (u n) s p (b n)
  have hq : PL (fun n => p^(a n)) :=
    hb.mono (Eventually.of_forall fun n => Nat.pow_le_pow_right hp.pos (ha n).1)
  have hmin := hper.mono fun n he => (ha n).2 he
  obtain ⟨d,C,hcir⟩ := h
  refine ⟨a, hq, hmin, d+2+4, C+20, ?_⟩
  have hsize := ((PL.const 10).mul ((PL.const 2).mul ((PL.const s).mul hq))).small
  filter_upwards [hmin, hcir, ((PL.const 10).mul hu).small, hsize, hq.small,
    eventually_ge_atTop (20 : ℕ)] with n hc hd hu' hs' hq' hn
  let W := (n+2)^(C+20)
  have hW : n+2 ≤ W := Nat.le_self_pow (by omega : C+20 ≠ 0) _
  have hw : (p^(a n))^20 ≤ W :=
    (Nat.pow_le_pow_left (by omega : p^(a n) ≤ n+2) 20).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 20 ≤ C+20))
  have hd' : RC p W d (Lift g (F n) n) :=
    hd.widen (Nat.pow_le_pow_right (by omega) (by omega : C ≤ C+20))
  have ht := PolyNecessary.block_test (m := n/10) hg hs hx hp hc.1 hc.2
    (by omega) (by omega) (by omega) (by omega) hd'
  have H := expand_blocks (n := n) (pow_pos hp.pos (a n)) (by omega)
    (by omega : 20 ≤ W) hw ht 0
  convert H using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [ZPred, decide_eq_true_eq]
  rw [Nat.zero_mod]

/-- Necessity in the polynomial-size normal form with the smallest
prime-power modulus for the chosen trim. -/
theorem poly_mod_necessary_minimal (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (h : PolyRect p g F) :
    ∃ u a : ℕ → ℕ, PL u ∧ PL (fun n => p^(a n)) ∧
      (∀ᶠ n in atTop, Central (F n) n (u n) (s*p^(a n)) ∧
        ∀ c, Central (F n) n (u n) (s*p^c) → a n ≤ c) ∧
      PolyZ p (fun n => p^(a n)) := by
  obtain ⟨u,b,hu,hb,hper⟩ := mod_necessary hg hs hx hp geo (poly_to_q h)
  obtain ⟨a,ha,hmin,hz⟩ := poly_mod_at_trim hg hs hx hp h hu hb hper
  exact ⟨u,a,hu,ha,hmin,hz⟩

theorem poly_mod_necessary (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (h : PolyRect p g F) : PolyNormal F s p := by
  obtain ⟨u,a,hu,ha,hmin,hz⟩ := poly_mod_necessary_minimal hg hs hx hp geo h
  exact ⟨u,a,hu,ha,hmin.mono fun _ hn => hn.1,hz⟩

end PHCC

end PartPolyNecessary


/-! ## ProbRank -/
section PartProbRank

namespace PHCC
open Filter

/-- For each sufficiently large length, every random seed supplies a matrix
of the stated rank. At every input pair at least two thirds of seeds succeed. -/
def PLRank {X Y : Type} [Fintype X] [Fintype Y] (p : ℕ) [Fact p.Prime]
    (g : X → Y → Bool) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ d : ℕ → ℕ, PL d ∧ ∀ᶠ n in atTop,
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (P : Ω → Matrix (Fin n → X) (Fin n → Y) (ZMod p)),
      (∀ w, (P w).rank ≤ 2^(d n)) ∧
      ∀ x y, 3 * (∑ w, if P w x y = ((Lift g (F n) n x y).toNat : ZMod p)
        then 0 else 1) ≤ Fintype.card Ω


section Amplification
variable {X Y K : Type} [Fintype X] [Fintype Y] [Field K]

/-- A field homomorphism transports a rank factorization. -/
theorem rk_field_map {L : Type} [Field L] (φ : K →+* L) (A : Matrix X Y K) :
    Matrix.rank (Matrix.of fun x y => φ (A x y)) ≤ A.rank := by
  obtain ⟨u,v,h⟩ := rk_decompose A
  have h' := rk_bound (Matrix.of fun x y => φ (A x y)) (fun i x => φ (u i x))
    (fun i y => φ (v i y)) (by
      intro x y
      simp only [Matrix.of_apply,h,map_sum,map_mul])
  simpa only [Fintype.card_fin] using h'

theorem rank_maj3 (A B C : Matrix X Y K) (R : ℕ) (hR : 1 ≤ R)
    (ha : A.rank ≤ R) (hb : B.rank ≤ R) (hc : C.rank ≤ R) :
    Matrix.rank (Matrix.of fun x y => maj3 (A x y) (B x y) (C x y)) ≤ 4*R^3 := by
  let U := Matrix.of fun x y => A x y * B x y
  let V := Matrix.of fun x y => A x y * C x y
  let W := Matrix.of fun x y => B x y * C x y
  let T := Matrix.of fun x y => U x y * C x y
  have hu : U.rank ≤ R*R := (rk_pointwise_mul A B).trans (Nat.mul_le_mul ha hb)
  have hv : V.rank ≤ R*R := (rk_pointwise_mul A C).trans (Nat.mul_le_mul ha hc)
  have hw : W.rank ≤ R*R := (rk_pointwise_mul B C).trans (Nat.mul_le_mul hb hc)
  have ht : ((2:K) • T).rank ≤ R*R*R :=
    (rk_smul _ T).trans ((rk_pointwise_mul U C).trans (Nat.mul_le_mul hu hc))
  have he : (Matrix.of fun x y => maj3 (A x y) (B x y) (C x y)) =
      U+V+W-(2:K) • T := by
    ext x y
    simp only [U,V,W,T,Matrix.of_apply,maj3,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he,pow_succ,pow_two]
  have h₁ := rk_add U V
  have h₂ := rk_add (U+V) W
  have h₃ := rk_sub (U+V+W) ((2:K) • T)
  have h₄ := Nat.le_mul_of_pos_right (R*R) hR
  omega

private def packed (P : X × Y → K) : Matrix X Y K := Matrix.of fun x y => P (x,y)

/-- Three extra bits in the rank exponent absorb the four terms of majority. -/
private def rankSeed (d : ℕ) (P : X × Y → K) : Prop :=
  3 ≤ d ∧ (packed P).rank ≤ 2^(d-3)

omit [Fintype X] [Fintype Y] in
private theorem seed_mono {a b : ℕ} {P : X × Y → K} (h : a ≤ b)
    (ha : rankSeed a P) : rankSeed b P :=
  ⟨ha.1.trans h,ha.2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

private theorem seed_maj {d : ℕ} {P Q R : X × Y → K}
    (hp : rankSeed d P) (hq : rankSeed d Q) (hr : rankSeed d R) :
    rankSeed (3*d) (fun z => maj3 (P z) (Q z) (R z)) := by
  have hd := hp.1
  refine ⟨by omega,?_⟩
  refine (rank_maj3 (packed P) (packed Q) (packed R) _ (Nat.one_le_pow _ _ (by decide))
    hp.2 hq.2 hr.2).trans ?_
  rw [← Nat.pow_mul, show 4 = (2:ℕ)^2 by decide, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Amplification

/-- Amplify an entrywise randomized rank approximation, then fix the seed
for any finite sample of input pairs and extend scalars to K. -/
theorem rank_sim (K : Type) [Field K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} {f : X → Y → Bool}
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Matrix X Y (ZMod p)) (hG : ∀ w, (P w).rank ≤ 2^d)
    (he : ∀ x y, 3 * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1) ≤ Fintype.card Ω)
    (k : ℕ) {I : Type} [Fintype I] (r : I → X) (c : I → Y) :
    ∃ A : Matrix X Y K, A.rank ≤ 2^(108*(k+1)^2*(d+3)) ∧
      2^k * (∑ i, if A (r i) (c i) = ((f (r i) (c i)).toNat : K)
        then 0 else 1) ≤ Fintype.card I := by
  let Q (w : Ω) (z : X × Y) := P w z.1 z.2
  have hQ (w : Ω) : rankSeed (d+3) (Q w) := by
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_cancel]
    exact hG w
  obtain ⟨B,hB,hE⟩ := boost_fix rankSeed seed_mono seed_maj (fun z => f z.1 z.2)
    (d+3) k Q hQ (fun z => he z.1 z.2) (fun i => (r i,c i))
  let φ := ZMod.castHom (show p ∣ p from dvd_refl _) K
  refine ⟨_, (rk_field_map φ (packed B)).trans
    (hB.2.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))), ?_⟩
  refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)).trans hE
  intro i _
  by_cases h : B (r i,c i) = ((f (r i) (c i)).toNat : ZMod p)
  · simp [packed,h]
  · simp only [h,ite_false]
    split <;> omega

end PHCC

end PartProbRank


/-! ## RankPointwise -/
section PartRankPointwise

/-!
# Pointwise rank simulation of rectangle circuits

A circuit with fan-in W and depth d has at most W^d leaves after unfolding.
Use an ordinary input variable for each leaf. Each player computes their half
of each rectangle, so the resulting communication matrix is a submatrix of
an AND lift. This reduces the proof to the ordinary circuit simulation.
-/

namespace PHCC
open Filter

variable {X Y : Type} {n m W p d : ℕ}

/-- Rename the input variables of an ordinary circuit. -/
theorem QC.rename {f : Bits n → Bool} (h : QC p W d f) (e : Fin n → Fin m) :
    QC p W d (fun z : Bits m => f (fun j => z (e j))) := by
  induction h with
  | input d i => exact QC.input d (e i)
  | const d b => exact QC.const d b
  | neg _ ih => exact .neg ih
  | conj h f _ ih =>
    exact .conj h (fun i z => f i (fun j => z (e j))) ih
  | modp h hp f _ ih =>
    exact .modp h hp (fun i z => f i (fun j => z (e j))) ih
  | pad _ ih => exact .pad ih

namespace RankPointwise

/-- Allocate disjoint blocks to the children using their actual index type.
The remaining positions, if any, can take the constant value false. -/
private theorem pack {ι : Type} [Fintype ι] (hw : Fintype.card ι ≤ W)
    {f : ι → X → Y → Bool}
    (h : ∀ i, ∃ (A : X → Bits (W^d)) (B : Y → Bits (W^d)) (g : Bits (W^d) → Bool),
      QC p W d g ∧ ∀ x y, g (fun j => A x j && B y j) = f i x y) :
    ∃ (A : X → Bits (W^(d+1))) (B : Y → Bits (W^(d+1))) (g : ι → Bits (W^(d+1)) → Bool),
      (∀ i, QC p W d (g i)) ∧ ∀ i x y, g i (fun j => A x j && B y j) = f i x y := by
  choose A B g hg he using h
  have hcard : Fintype.card (ι × Fin (W^d)) ≤ Fintype.card (Fin (W^(d+1))) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.pow_succ']
    exact Nat.mul_le_mul_right _ hw
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let a (x : X) := Function.extend e (fun ij => A ij.1 x ij.2) (fun _ => false)
  let b (y : Y) := Function.extend e (fun ij => B ij.1 y ij.2) (fun _ => false)
  let G (i : ι) (z : Bits (W^(d+1))) := g i (fun j => z (e (i,j)))
  refine ⟨a, b, G, fun i => (hg i).rename (fun j => e (i,j)), ?_⟩
  intro i x y
  simp only [G, a, b, e.injective.extend_apply]
  exact he i x y

end RankPointwise

/-- Unfold the circuit and replace each rectangle occurrence by its own bit. -/
theorem RC.leaf_variables {f : X → Y → Bool} (h : RC p W d f) (hw : 1 ≤ W) :
    ∃ (A : X → Bits (W^d)) (B : Y → Bits (W^d)) (g : Bits (W^d) → Bool),
      QC p W d g ∧ ∀ x y, g (fun j => A x j && B y j) = f x y := by
  have hunit : Fintype.card Unit ≤ W := by simpa using hw
  induction h with
  | rect d u v =>
    let j : Fin (W^d) := ⟨0, pow_pos hw _⟩
    exact ⟨fun x _ => u x, fun y _ => v y, fun z => z j, QC.input d j, fun _ _ => rfl⟩
  | @neg d f _ ih =>
    obtain ⟨A,B,g,hg,he⟩ := RankPointwise.pack (f := fun _ : Unit => f) hunit (fun _ => ih)
    exact ⟨A,B,_,QC.neg (hg ()), fun x y => congrArg Bool.not (he () x y)⟩
  | @pad d f _ ih =>
    obtain ⟨A,B,g,hg,he⟩ := RankPointwise.pack (f := fun _ : Unit => f) hunit (fun _ => ih)
    exact ⟨A,B,_,QC.pad (hg ()), he ()⟩
  | @conj d ι _ hi f _ ih =>
    obtain ⟨A,B,g,hg,he⟩ := RankPointwise.pack hi ih
    refine ⟨A,B,_,QC.conj hi g hg, ?_⟩
    intro x y
    simp only [he]
  | @modp d ι _ hi hp f _ ih =>
    obtain ⟨A,B,g,hg,he⟩ := RankPointwise.pack hi ih
    refine ⟨A,B,_,QC.modp hi hp g hg, ?_⟩
    intro x y
    simp only [he]

variable [Fintype X] [Fintype Y] [Fact p.Prime]

omit [Fintype X] in
/-- Each matrix has bounded rank. Each input pair is answered incorrectly
by at most a 2^(-k) fraction of the seeds. -/
theorem rc_pointwise {b : ℕ} {f : X → Y → Bool} (k : ℕ) (hf : RC p (2^b) d f) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
      (∀ w, (P w).rank ≤ 2^((b*d+1)*(((p-1)*(k+d*(b+1)+1))^d))) ∧
      ∀ x y, 2^k * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω := by
  obtain ⟨A, B, g, hg, hgf⟩ := hf.leaf_variables (Nat.one_le_pow _ _ (by decide))
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := qc_degree (Fact.out : Nat.Prime p) k hg
  let H (w : Ω) : Matrix (Bits ((2^b)^d)) (Bits ((2^b)^d)) (ZMod p) :=
    Matrix.of fun u v => P w (fun j => u j && v j)
  refine ⟨Ω, hΩ, hne, fun w => (H w).submatrix A B, ?_, ?_⟩
  · intro w
    have hr : (H w).rank ≤ ((2^b)^d+1)^(((p-1)*(k+d*(b+1)+1))^d) :=
      degree_and_rank (RingHom.id (ZMod p)) (hP w)
    refine ((Matrix.rank_submatrix_le (H w) A B).trans hr).trans ?_
    rw [Nat.pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    rw [← Nat.pow_mul, Nat.pow_succ]
    have := Nat.one_le_pow (b*d) 2 (by decide)
    omega
  · intro x y
    have hh := he (fun j => A x j && B y j)
    rw [hgf] at hh
    exact hh

/-- A constant-depth quasipolynomial-size rectangle circuit with MOD p
gates has polylogarithmic log probabilistic rank over the prime field. -/
theorem rc_to_plrank (g : X → Y → Bool) (F : ℕ → ℕ → Bool)
    (b : ℕ → ℕ) (hb : PL b) (d : ℕ)
    (hc : ∀ᶠ n in atTop, RC p (2^(b n)) d (Lift g (F n) n)) :
    PLRank p g F := by
  have hdeg : PL (fun n => ((p-1)*(2+d*(b n+1)+1))^d) :=
    ((PL.const (p-1)).mul (((PL.const 2).add
      ((PL.const d).mul (hb.add (PL.const 1)))).add (PL.const 1))).pow d
  refine ⟨_, ((hb.mul (PL.const d)).add (PL.const 1)).mul hdeg, ?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := rc_pointwise 2 hn
  exact ⟨Ω, hΩ, hne, P, hP, fun x y =>
    (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans (he x y)⟩

end PHCC

end PartRankPointwise


/-! ## RankCriterion -/
section PartRankCriterion

/-! The two remaining equivalences of Sections 6 and 7. -/
namespace PHCC
open Filter

variable {X Y : Type} [Fintype X] {g : X → Y → Bool} {p s : ℕ}

theorem poly_mod_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) : PolyRect p g F ↔ PolyNormal F s p :=
  ⟨poly_mod_necessary hg hs hx hp geo, poly_mod_sufficient hs hx.mp hp⟩

variable [Fintype Y] [Fact p.Prime]

theorem rank_necessary (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo : Geometry p)
    {F : ℕ → ℕ → Bool} (h : PLRank p g F) : PrimePeriod F s p := by
  obtain ⟨d,hd,hP⟩ := h
  have hB := ((PL.const 108).mul (((PL.base.add (PL.const 32)).add (PL.const 1)).pow 2)).mul
    (hd.add (PL.const 3))
  apply period_of_lists hg hs hx Fact.out geo id F _ hB
  intro K _ _ _
  filter_upwards [hP] with n hn
  obtain ⟨Ω,hf,hnon,P,hG,he⟩ := hn
  intro I _ r c
  exact rank_sim K p (f:=Lift g (F n) n) P hG he (Nat.log 2 n + 2 + 32) r c

theorem rank_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo : Geometry p) (F : ℕ → ℕ → Bool) :
    QRect p g F ↔ PLRank p g F := by
  constructor
  · rintro ⟨d,b,hb,hc⟩
    exact rc_to_plrank g F b hb d hc
  · intro h
    exact (modular_classification hg hs hx Fact.out geo F).mpr (rank_necessary hg hs hx geo h)

/-- Section 6. All four qualitative formulations with the same prime. -/
theorem degree_rank_circuits (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo : Geometry p) (F : ℕ → ℕ → Bool) :
    (QRect p g F ↔ PLRank p g F) ∧
    (QRect p g F ↔ ∀ r < s, AtDegree (partLength s r) (partProfile F s r) p) ∧
    (QRect p g F ↔ ∀ r < s, AtQuery (partLength s r) (partProfile F s r) p) :=
  ⟨rank_classification hg hs hx geo F, degree_classification hg hs hx Fact.out geo F,
   ordinary_classification hg hs hx Fact.out geo F⟩

end PHCC

end PartRankCriterion


/-! ## ParityLayer -/
section PartParityLayer

/-!
# Modular lower bounds for majority and the exact middle layer

Every lifted majority or exact-middle profile violates all admissible short
central periods. For the AND lift the lower bound applies to ordinary
circuits with a bottom layer of arbitrary affine parities on the 2n bits.
The geometric hypothesis is for just the chosen characteristic.
-/

namespace PHCC

open Filter

variable {X Y : Type} {g : X → Y → Bool} {p : ℕ}

private theorem no_short_period (hg : DependsOnBoth g) (hp : p.Prime)
    (geo : Geometry p) (F : ℕ → ℕ → Bool)
    (hF : ∀ n u q : ℕ, 0 < q → 4*(u+q) ≤ n → ¬ Central (F n) n u q) :
    ¬ QRect p g F := by
  intro h
  obtain ⟨s, hs, hx⟩ : ∃ s : ℕ, (s = 1 ∨ s = 2) ∧ (s = 2 ↔ IsXorGadget g) := by
    by_cases e : IsXorGadget g
    · exact ⟨2, .inr rfl, by simp [e]⟩
    · exact ⟨1, .inl rfl, by simp [e]⟩
  obtain ⟨u, a, hu, ha, hc⟩ := mod_necessary hg hs hx hp geo h
  have hsize := ((PL.const 4).mul (hu.add ((PL.const s).mul ha))).small
  obtain ⟨n, hn, hn'⟩ := (hsize.and hc).exists
  exact hF n (u n) (s*p^(a n)) (Nat.mul_pos (by omega) (pow_pos hp.pos _)) hn hn'

/-- Majority of any genuine two-party gadget is hard even with MOD p gates. -/
theorem majority_not_qrect (hg : DependsOnBoth g) (hp : p.Prime) (geo : Geometry p) :
    ¬ QRect p g (fun n j => decide ((n+1)/2 ≤ j)) := by
  apply no_short_period hg hp geo
  intro n u q hq hn hc
  have hj := hc ((n+1)/2 - 1) (by omega) (by omega)
  simp only [decide_eq_decide] at hj
  omega

/-- The same conclusion for the single layer at floor(n/2). -/
theorem middle_not_qrect (hg : DependsOnBoth g) (hp : p.Prime) (geo : Geometry p) :
    ¬ QRect p g (fun n j => decide (j = n/2)) := by
  apply no_short_period hg hp geo
  intro n u q hq hn hc
  have hj := hc (n/2) (by omega) (by omega)
  simp only [decide_eq_decide] at hj
  have hh := hj.mp trivial
  omega

/-- The two masks specify an arbitrary subset of all 2n coordinates.
The offset c allows complementation and constants. -/
def affineParity {n : ℕ} (a b : Bits n) (c : Bool) (x y : Bits n) : Bool :=
  decide ((c.toNat + bitOverlap a x + bitOverlap b y) % 2 = 1)

/-- Sending just the first local parity suffices for each affine leaf. -/
theorem affineParity_rect {n W : ℕ} (hw : 2 ≤ W) (a b : Bits n) (c : Bool) :
    RC p W 3 (affineParity a b c) := by
  let msg := fun x : Bits n =>
    (⟨(c.toNat + bitOverlap a x) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
  let v := fun (t : Fin 2) (y : Bits n) => decide ((t.val + bitOverlap b y) % 2 = 1)
  have h := Upper.localMessage (p := p) (by simpa using hw : Fintype.card (Fin 2) ≤ W) msg v
  convert h using 1
  funext x y
  simp only [affineParity, msg, v, Nat.mod_add_mod]

/-- A parity layer on the original input bits, with AND, NOT and MOD p
above it. OR is available by De Morgan's law. -/
inductive ParityCircuit {n : ℕ} (p W : ℕ) : ℕ → (Bits n → Bits n → Bool) → Prop
  | leaf (d : ℕ) (a b : Bits n) (c : Bool) : ParityCircuit p W d (affineParity a b c)
  | neg {d : ℕ} {f : Bits n → Bits n → Bool} :
      ParityCircuit p W d f → ParityCircuit p W (d+1) (fun x y => !(f x y))
  | conj {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W)
      (f : ι → Bits n → Bits n → Bool) (hs : ∀ i, ParityCircuit p W d (f i)) :
      ParityCircuit p W (d+1) (fun x y => decide (∀ i, f i x y = true))
  | modp {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W) (hp : p ≠ 0)
      (f : ι → Bits n → Bits n → Bool) (hs : ∀ i, ParityCircuit p W d (f i)) :
      ParityCircuit p W (d+1) (fun x y => decide ((∑ i, (f i x y).toNat) % p = 0))
  | pad {d : ℕ} {f : Bits n → Bits n → Bool} :
      ParityCircuit p W d f → ParityCircuit p W (d+1) f

/-- Replacing the entire bottom layer incurs only three extra levels. -/
theorem ParityCircuit.to_rect {n W W' d : ℕ} {f : Bits n → Bits n → Bool}
    (h : ParityCircuit p W d f) (hw : W ≤ W') (h2 : 2 ≤ W') : RC p W' (3+d) f := by
  induction h with
  | leaf d a b c => exact Upper.up (affineParity_rect h2 a b c) (by omega)
  | neg _ ih => exact RC.neg ih
  | conj h f _ ih => exact RC.conj (h.trans hw) f ih
  | modp h hp f _ ih => exact RC.modp (h.trans hw) hp f ih
  | pad _ ih => exact RC.pad ih

/-- Quasipolynomial size, fixed depth and an affine parity layer. -/
def QParityLayer (p : ℕ) : Set Language := {L | ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧
  ∀ᶠ n in atTop, ParityCircuit p (2^(b n)) d (L n)}

theorem parity_layer_to_rect {F : ℕ → ℕ → Bool} (h : intersection F ∈ QParityLayer p) :
    QRect p Bool.and F := by
  obtain ⟨d,b,hb,hc⟩ := h
  refine ⟨3+d, _, hb.add (PL.const 1), ?_⟩
  filter_upwards [hc] with n hn
  exact hn.to_rect (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    (Nat.le_self_pow (by omega) _)

theorem majority_not_parity_layer (hp : p.Prime) (geo : Geometry p) :
    Majority ∉ QParityLayer p :=
  fun h => majority_not_qrect and_dep hp geo (parity_layer_to_rect h)

theorem middle_not_parity_layer (hp : p.Prime) (geo : Geometry p) :
    Middle ∉ QParityLayer p :=
  fun h => middle_not_qrect and_dep hp geo (parity_layer_to_rect h)

/-- In particular, MAJ of pairwise ANDs is outside quasipolynomial-size
AC⁰[3] with arbitrary affine parities on the original inputs. -/
theorem majority_not_ac03_parity (geo : Geometry 3) : Majority ∉ QParityLayer 3 :=
  majority_not_parity_layer Nat.prime_three geo

end PHCC

end PartParityLayer


/-! ## ParityProfile -/
section PartParityProfile

/-!
# Symmetric query circuits over affine parity leaves

For necessity, substitute the XOR of two strings. For sufficiency, only
the individual coordinates and one extra parity bit are needed. When q
is odd, the two parity classes have separate q-periodic extensions.
-/

namespace PHCC
open Filter Finset

/-- A mask selects a subset of the original coordinates. The offset
allows either convention for the output of a parity gate. -/
def parityBit {n : ℕ} (a : Bits n) (b : Bool) (z : Bits n) : Bool :=
  decide ((b.toNat + bitOverlap a z) % 2 = 1)

/-- An ordinary circuit with at most W affine parities as its inputs. -/
def ParityQuery {n : ℕ} (p W d : ℕ) (f : Bits n → Bool) : Prop :=
  ∃ k ≤ W, ∃ (a : Fin k → Bits n) (b : Bits k) (G : Bits k → Bool),
    QC p W d G ∧ ∀ z, G (fun i => parityBit (a i) (b i) z) = f z

def QParityQuery (p : ℕ) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧
    ∀ᶠ n in atTop, ParityQuery p (2^(b n)) d (queryLift (F n) n)

namespace ParityQuery
variable {n k p W d u q : ℕ}

private theorem xor_mask (a x y : Bits n) (S : Finset (Fin n)) :
    (∑ i ∈ S, (a i && (x i ^^ y i)).toNat) ≡
      (∑ i ∈ S, (a i && x i).toNat) + (∑ i ∈ S, (a i && y i).toNat) [MOD 2] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi, Nat.add_add_add_comm]
    exact Nat.ModEq.add (by cases a i <;> cases x i <;> cases y i <;> decide) ih

private theorem parity_substitution (a : Bits n) (b : Bool) :
    (fun x y : Bits n => parityBit a b (fun i => x i ^^ y i)) =
      affineParity a a b := by
  funext x y
  have h := Nat.ModEq.add (Nat.ModEq.refl b.toNat) (xor_mask a x y univ)
  simp only [Nat.ModEq, ← Nat.add_assoc] at h
  simp only [parityBit, affineParity, bitOverlap, h]
  rfl

private theorem substitute {G : Bits k → Bool} (h : QC p W d G)
    (t : Fin k → Bits n → Bits n → Bool) (ht : ∀ i, RC p W 3 (t i)) :
    RC p W (3+d) (fun x y => G (fun i => t i x y)) := by
  induction h with
  | input d i => exact Upper.up (ht i) (by omega)
  | const d b => exact Upper.constant b
  | neg _ ih => exact .neg ih
  | conj hw f _ ih => exact .conj hw (fun j x y => f j (fun i => t i x y)) ih
  | modp hw hp f _ ih => exact .modp hw hp (fun j x y => f j (fun i => t i x y)) ih
  | pad _ ih => exact .pad ih

theorem lift_xor {F : ℕ → Bool} {W' : ℕ} (h : ParityQuery p W d (queryLift F n))
    (hw : W ≤ W') (h2 : 2 ≤ W') : RC p W' (3+d) (Lift Bool.xor F n) := by
  obtain ⟨k, _, a, b, G, hG, he⟩ := h
  let t := fun (j : Fin k) (x y : Bits n) => parityBit (a j) (b j) (fun i => x i ^^ y i)
  have ht : ∀ i, RC p W' 3 (t i) := by
    intro i
    unfold t
    rw [parity_substitution]
    exact affineParity_rect h2 _ _ _
  convert substitute (hG.widen hw) t ht using 1
  funext x y
  exact (he (fun i => x i ^^ y i)).symm

/-- Split a profile by total parity. On the other parity class, use the
value q steps to the right. -/
private def branch (F : ℕ → Bool) (q : ℕ) (b : Bool) (j : ℕ) :=
  if decide (j % 2 = 1) = b then F j else F (j+q)

private theorem branch_period {F : ℕ → Bool} (hc : Central F n u (2*q))
    (hodd : q % 2 = 1) (b : Bool) : Central (branch F q b) n (u+q) q := by
  intro j hj hj'
  have flip : decide ((j+q) % 2 = 1) ≠ decide (j % 2 = 1) := by
    simp only [decide_eq_decide, ne_eq]
    omega
  have he := hc j (by omega) (by omega)
  rw [show j + 2*q = j + q + q by omega] at he
  unfold branch
  split <;> split <;> grind

private def masks (j : Fin (n+1)) (i : Fin n) : Bool :=
  decide (j.val = n ∨ j.val = i.val)

private theorem single_mask (i : Fin n) (z : Bits n) :
    parityBit (masks i.castSucc) false z = z i := by
  have hs : bitOverlap (masks i.castSucc) z = (z i).toNat := by
    unfold bitOverlap
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [masks]
    · intro j _ hj
      simp [masks, Nat.ne_of_lt i.isLt, mt Fin.ext (Ne.symm hj)]
  unfold parityBit
  rw [hs]
  cases z i <;> rfl

private theorem total_mask (z : Bits n) :
    parityBit (masks (Fin.last n)) false z = decide ((∑ i, (z i).toNat) % 2 = 1) := by
  simp [parityBit, masks, bitOverlap]

/-- Select between two ordinary circuits using one more input, the parity
of the original bits. The two branches may be different at each length. -/
private theorem select (F : ℕ → Bool) (G : Bool → ℕ → Bool) (h2 : 2 ≤ W)
    (hn : n+1 ≤ W) (hG : ∀ b, QC p W d (queryLift (G b) n))
    (he : ∀ j, G (decide (j%2=1)) j = F j) :
    ParityQuery p W (d+5) (queryLift F n) := by
  let f := fun (b : Bool) (z : Bits (n+1)) =>
    decide (z (Fin.last n) = b) && queryLift (G b) n (fun i => z i.castSucc)
  have hf : ∀ b, QC p W (d+2) (f b) := fun b =>
    QC.both h2 (QC.test (QC.input d (Fin.last n)) b)
      (QC.pad ((hG b).rename Fin.castSucc))
  have hc := QC.anyOf (by simpa using h2 : Fintype.card Bool ≤ W) f hf
  refine ⟨n+1, hn, masks, fun _ => false, _, hc, ?_⟩
  intro z
  apply Bool.eq_iff_iff.mpr
  simp only [f, queryLift, decide_eq_true_eq, Bool.and_eq_true, single_mask, total_mask]
  simp only [exists_eq_left', he]

/-- One additional global parity suffices even when arbitrary affine
parities are allowed. -/
theorem upper (F : ℕ → Bool) (hq : q = 1 ∨ (p.Prime ∧ ∃ a : ℕ, q = p^a))
    (hc : Central F n u (2*q)) :
    ParityQuery p ((n+p+2)^(u+2*q+2)) 29 (queryLift F n) := by
  let W := (n+p+2)^(u+2*q+2)
  have hw : n+p+2 ≤ W := Nat.le_self_pow (by omega : u+2*q+2 ≠ 0) _
  have h2 : 2 ≤ W := by omega
  have hn : n+1 ≤ W := by omega
  by_cases hodd : q%2 = 1
  · refine select (d := 24) F (branch F q) h2 hn ?_ ?_
    · intro b
      have h := qc_upper (branch F q b) hq (branch_period hc hodd b)
      rw [show u+q+q+2 = u+2*q+2 by omega] at h
      exact h
    · intro j
      simp [branch]
  · rcases hq with rfl | ⟨hp,a,rfl⟩
    · contradiction
    rcases hp.eq_two_or_odd' with rfl | hodd'
    · have hq' : 2*2^a = 1 ∨ (Nat.Prime 2 ∧ ∃ b : ℕ, 2*2^a = 2^b) :=
        .inr ⟨Nat.prime_two, a+1, (pow_succ' 2 a).symm⟩
      exact select F (fun _ => F) h2 hn (fun _ => qc_upper F hq' hc) (fun _ => rfl)
    · exact (hodd (Nat.odd_iff.mp hodd'.pow)).elim

end ParityQuery

variable {p : ℕ} {F : ℕ → ℕ → Bool}

theorem QParityQuery.lift_xor (h : QParityQuery p F) : QRect p Bool.xor F := by
  obtain ⟨d,b,hb,hc⟩ := h
  refine ⟨3+d, _, hb.add (PL.const 1), ?_⟩
  filter_upwards [hc] with n hn
  exact hn.lift_xor (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    (Nat.le_self_pow (by omega) _)

private theorem parity_query_upper (u q : ℕ → ℕ) (hu : PL u) (hq : PL q)
    (hpow : ∀ n, q n = 1 ∨ (p.Prime ∧ ∃ a : ℕ, q n = p^a))
    (hc : ∀ᶠ n in atTop, Central (F n) n (u n) (2*q n)) :
    QParityQuery p F := by
  obtain ⟨b, hb, hw⟩ := ((hu.add ((PL.const 2).mul hq)).add (PL.const 2)).exponential p
  refine ⟨29, b, hb, ?_⟩
  filter_upwards [hw, hc] with n hn hcen
  obtain ⟨k,hk,a,c,G,hG,he⟩ := ParityQuery.upper (F n) (hpow n) hcen
  exact ⟨k, hk.trans hn, a, c, G, hG.widen hn, he⟩

private theorem xor_dep : DependsOnBoth Bool.xor :=
  ⟨⟨false,true,true,by decide⟩,⟨true,false,true,by decide⟩⟩

private theorem xor_type : 2 = 2 ↔ IsXorGadget Bool.xor :=
  ⟨fun _ => ⟨id, id, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- Symmetric quasipolynomial-size circuits with affine parity leaves and
MOD p gates are exactly the profiles of central period 2 times a
polylogarithmic power of p. -/
theorem parity_profile_mod_iff (hp : p.Prime) (geo : Geometry p) (F : ℕ → ℕ → Bool) :
    QParityQuery p F ↔ PrimePeriod F 2 p := by
  refine ⟨fun h => mod_necessary xor_dep (.inr rfl) xor_type hp geo h.lift_xor, ?_⟩
  rintro ⟨u,a,hu,ha,hc⟩
  exact parity_query_upper u _ hu ha (fun n => .inr ⟨hp, a n, rfl⟩) hc

/-- Without MOD gates above the affine parity layer, the only required
central period is two. -/
theorem parity_profile_iff (geo2 : Geometry 2) (geo3 : Geometry 3) (F : ℕ → ℕ → Bool) :
    QParityQuery 0 F ↔ ShortPeriod F 2 := by
  refine ⟨fun h => ph_necessary xor_dep (.inr rfl) xor_type geo2 geo3 h.lift_xor, ?_⟩
  rintro ⟨u,hu,hc⟩
  exact parity_query_upper u _ hu (PL.const 1) (fun _ => .inl rfl) hc

end PHCC

end PartParityProfile


/-! ## SharpSim -/
section PartSharpSim

/-!
# Saving one power of the logarithm at the output gate

The final test only needs the requested output accuracy. The stronger
accuracy used for every child therefore contributes at most d-1 powers of
the logarithm to the degree. SignedQC counts only AND and MOD gates, with
OR obtainable by De Morgan's law and with negations on wires free.
-/

namespace PHCC

/-- Ordinary circuits on a list of bottom tests, with free wire negations.
One bit per test suffices even if that test is used at multiple gates. -/
inductive SignedQC {n : ℕ} (p W : ℕ) : ℕ → (Bits n → Bool) → Prop
  | input (d : ℕ) (i : Fin n) : SignedQC p W d (fun x => x i)
  | const (d : ℕ) (b : Bool) : SignedQC p W d (fun _ => b)
  | neg {d : ℕ} {f : Bits n → Bool} :
      SignedQC p W d f → SignedQC p W d (fun x => !(f x))
  | conj {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W)
      (f : ι → Bits n → Bool) (hs : ∀ i, SignedQC p W d (f i)) :
      SignedQC p W (d+1) (fun x => decide (∀ i, f i x = true))
  | modp {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W) (hp : p ≠ 0)
      (f : ι → Bits n → Bool) (hs : ∀ i, SignedQC p W d (f i)) :
      SignedQC p W (d+1) (fun x => decide ((∑ i, (f i x).toNat) % p = 0))
  | pad {d : ℕ} {f : Bits n → Bool} : SignedQC p W d f → SignedQC p W (d+1) f

variable {n p b d W : ℕ}

theorem QC.signed {f : Bits n → Bool} (hf : QC p W d f) : SignedQC p W d f := by
  induction hf with
  | input d i => exact .input d i
  | const d c => exact .const d c
  | neg _ ih => exact .pad (.neg ih)
  | conj h f _ ih => exact .conj h f ih
  | modp h hp f _ ih => exact .modp h hp f ih
  | pad _ ih => exact .pad ih

theorem SignedQC.disj {ι : Type} [Fintype ι] (hw : Fintype.card ι ≤ W)
    (f : ι → Bits n → Bool) (hf : ∀ i, SignedQC p W d (f i)) :
    SignedQC p W (d+1) (fun x => decide (∃ i, f i x = true)) := by
  have h := SignedQC.neg (.conj hw (fun i x => !(f i x)) (fun i => .neg (hf i)))
  convert h using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp

namespace QueryDegree

private def rootCost (p s k : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => ((p-1)*s)^d * (p-1) * (k+1)

private theorem rootCost_le {s k : ℕ} (p d : ℕ) (hs : k+1 ≤ s) :
    rootCost p s k d ≤ ((p-1)*s)^d := by
  cases d with
  | zero => simp [rootCost]
  | succ d =>
    rw [rootCost, Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hs

private theorem rootCost_pos {s : ℕ} (hp : 1 < p) (hs : 0 < s) (k d : ℕ) :
    1 ≤ rootCost p s k d := by
  cases d with
  | zero => exact le_rfl
  | succ d =>
    have h : 0 < p-1 := by omega
    rw [rootCost]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.mul_pos h hs) d) h) (Nat.succ_pos k)

private theorem sim_signed {K : Type} [Field K] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (b d k s : ℕ)
    {f : Bits n → Bool} (hf : SignedQC p (2^b) d f) (hs : k + d*(b+1) + 1 ≤ s) :
    ∃ A : Seed s b → Bits n → K,
      (∀ w, Deg (rootCost p s k d) (A w)) ∧
      ∀ z, 2^k * (∑ w, miss (A w z) (f z)) ≤ Fintype.card (Seed s b) := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hspos : 0 < s := by omega
  induction hf generalizing k with
  | input d i =>
    exact ⟨fun _ z => ((z i).toNat : K),
      fun _ => Deg.mono (rootCost_pos hp hspos k d) (Deg.var i), by simp [miss]⟩
  | const d c =>
    exact ⟨fun _ _ => (c.toNat : K),
      fun _ => Deg.mono (Nat.zero_le _) (Deg.const _), by simp [miss]⟩
  | @neg d f _ ih =>
    obtain ⟨A, hr, he⟩ := ih k hs
    refine ⟨fun w z => 1 - A w z, fun w => deg_minus (hr w), ?_⟩
    intro z
    refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)).trans (he z)
    intro w _
    unfold miss
    by_cases hh : A w z = ((f z).toNat : K)
    · cases h' : f z <;> simp [hh, h']
    · rw [ite_eq_right hh]; split <;> omega
  | @pad d f _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A, hr, he⟩ := ih k (by omega)
    refine ⟨A, fun w => Deg.mono ((rootCost_le p d (by omega : k+1 ≤ s)).trans ?_) (hr w), he⟩
    rw [rootCost]
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < p-1)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  | @modp d ι _ hw _ f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using fun i => ih i (k+b+1) (by omega)
    obtain ⟨B, hB, eB⟩ := mod_gate p k b _ hw A f hr he
    refine ⟨B, fun w => Deg.mono ?_ (hB w), eB⟩
    rw [rootCost]
    exact (Nat.mul_le_mul_right _ (rootCost_le p d (by omega : k+b+1+1 ≤ s))).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  | @conj d ι _ hw f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using fun i => ih i (k+b+1) (by omega)
    obtain ⟨t, ht, hbad⟩ := mask_bad (K := K) hw (by omega : k+1 ≤ s)
    obtain ⟨B, hB, eB⟩ := and_gate p k b _ hw A f hr he t ht hbad
    refine ⟨B, fun w => Deg.mono ?_ (hB w), eB⟩
    rw [rootCost]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (rootCost_le p d (by omega : k+b+1+1 ≤ s)))

end QueryDegree

variable [Fact p.Prime]

/-- At fixed error, a depth-d circuit with free negations needs only d−1
powers of the logarithmic fan-in bound for its probabilistic degree. -/
theorem qc_degree_sharp (k : ℕ) (hd : 1 ≤ d) {g : Bits n → Bool}
    (hg : SignedQC p (2^b) d g) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, Deg (((p-1)*(k+d*(b+1)+1))^(d-1)*(p-1)*(k+1)) (P w)) ∧
      ∀ z, 2^k * (∑ w, if P w z = ((g z).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω := by
  obtain ⟨P, hP, he⟩ := QueryDegree.sim_signed (K := ZMod p) p b d k _ hg le_rfl
  refine ⟨QueryDegree.Seed (k+d*(b+1)+1) b, inferInstance, inferInstance, P, ?_, he⟩
  cases d with
  | zero => omega
  | succ d => exact hP

variable {X Y : Type} [Fintype Y]

/-- Simulation of a signed circuit on n rectangle tests. The bound t controls
the number of distinct tests, and b controls the fan-in. For circuits of
size at most 2^b, one can take t = b. -/
theorem signed_rectangle_rank {t : ℕ} (k : ℕ) (hd : 1 ≤ d) (hn : n ≤ 2^t)
    {g : Bits n → Bool} (hg : SignedQC p (2^b) d g) (A : X → Bits n) (B : Y → Bits n) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
      (∀ w, (P w).rank ≤ 2^((t+1)*(((p-1)*(k+d*(b+1)+1))^(d-1))*(p-1)*(k+1))) ∧
      ∀ x y, 2^k * (∑ w, if P w x y = ((g (fun j => A x j && B y j)).toNat : ZMod p)
        then 0 else 1) ≤ Fintype.card Ω := by
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := qc_degree_sharp k hd hg
  let H (w : Ω) : Matrix (Bits n) (Bits n) (ZMod p) :=
    Matrix.of fun u v => P w (fun j => u j && v j)
  refine ⟨Ω, hΩ, hne, fun w => (H w).submatrix A B, ?_, ?_⟩
  · intro w
    have hr : (H w).rank ≤ (n+1)^(((p-1)*(k+d*(b+1)+1))^(d-1)*(p-1)*(k+1)) :=
      degree_and_rank (RingHom.id (ZMod p)) (hP w)
    refine ((Matrix.rank_submatrix_le (H w) A B).trans hr).trans ?_
    rw [Nat.mul_assoc (t+1) _ (p-1), Nat.mul_assoc (t+1) _ (k+1), Nat.pow_mul 2 (t+1)]
    refine Nat.pow_le_pow_left ?_ _
    rw [Nat.pow_succ]
    have := Nat.one_le_pow t 2 (by decide)
    omega
  · exact fun x y => he (fun j => A x j && B y j)

/-- The earlier fan-in model allows the same bound by unfolding. It counts
a negation as one layer. The signed theorem above also handles free negations. -/
theorem rc_pointwise_sharp (k : ℕ) (hd : 1 ≤ d) {f : X → Y → Bool}
    (hf : RC p (2^b) d f) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
      (∀ w, (P w).rank ≤ 2^((b*d+1)*(((p-1)*(k+d*(b+1)+1))^(d-1))*(p-1)*(k+1))) ∧
      ∀ x y, 2^k * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω := by
  obtain ⟨A, B, g, hg, hgf⟩ := hf.leaf_variables (Nat.one_le_pow _ _ (by decide))
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := signed_rectangle_rank (t := b*d) k hd
    (by rw [Nat.pow_mul]) hg.signed A B
  refine ⟨Ω, hΩ, hne, P, hP, ?_⟩
  intro x y
  have hh := he x y
  rw [hgf] at hh
  exact hh

end PHCC

end PartSharpSim


/-! ## OddCount -/
section PartOddCount

namespace PHCC.Influence
open Finset

/-- For a set of one or two bits, odd intersection means exactly one hit. -/
theorem odd_count {n s : ℕ} (hs : s = 1 ∨ s = 2) (S : Finset (Fin n)) :
    (((univ : Finset (Fin n)).powersetCard s).filter (fun T => (S ∩ T).card = 1)).card =
      S.card * (n - S.card).choose (s - 1) := by
  have h : #((S.powersetCard 1) ×ˢ ((univ \ S).powersetCard (s-1))) =
      S.card * (n - S.card).choose (s - 1) := by
    rw [card_product, card_powersetCard, card_powersetCard,
      card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, Nat.choose_one_right]
  rw [← h]
  refine card_bij' (fun T _ => (S ∩ T, T \ S)) (fun P _ => P.1 ∪ P.2) ?_ ?_ ?_ ?_
  · intro T ht
    simp only [mem_filter,mem_powersetCard] at ht
    have he : T \ S = T \ (S ∩ T) := by
      ext i; simp only [mem_sdiff,mem_inter]; tauto
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,ht.2⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ T) (Subset.rfl),?_⟩⟩
    rw [he,card_sdiff_of_subset inter_subset_right,ht.2,ht.1.2]
  · rintro ⟨A,B⟩ h
    simp only [mem_product, mem_powersetCard] at h
    obtain ⟨⟨ha,ca⟩,⟨hb,cb⟩⟩ := h
    have hb' : ∀ i ∈ B, i ∉ S := fun _ hi => (mem_sdiff.mp (hb hi)).2
    have hd : Disjoint A B := disjoint_left.mpr fun _ hi hj => hb' _ hj (ha hi)
    have he : S ∩ (A ∪ B) = A := by
      ext i; simp only [mem_inter,mem_union]; grind
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_union_of_disjoint hd,ca,cb]; omega⟩,by rw [he,ca]⟩
  · intro T _
    ext i; simp only [mem_union,mem_sdiff,mem_inter]; tauto
  · rintro ⟨A,B⟩ h
    simp only [mem_product,mem_powersetCard] at h
    have ha := h.1.1
    have hb : ∀ i ∈ B, i ∉ S := fun _ hi => (mem_sdiff.mp (h.2.1 hi)).2
    apply Prod.ext <;> ext i <;> simp only [mem_inter,mem_union,mem_sdiff] <;> grind

end PHCC.Influence

end PartOddCount


/-! ## Fourier -/
section PartFourier

/-!
# Walsh expansion and the sensitivity identities

An input X and a frequency S are both subsets of the n coordinates.
All expectations are exact rational averages on the Boolean cube.
-/

namespace PHCC.Influence

open Finset

variable {n s : ℕ}

/-- The sign of the Boolean function at input X. -/
def profileSign (F : ℕ → Bool) (X : Finset (Fin n)) : ℚ :=
  if F X.card then -1 else 1

/-- The Walsh character indexed by S. -/
def character (S X : Finset (Fin n)) : ℚ :=
  ∏ i ∈ S, if i ∈ X then (-1:ℚ) else 1

/-- The normalized Walsh coefficient of the sign profile. -/
def walsh (F : ℕ → Bool) (S : Finset (Fin n)) : ℚ :=
  (∑ X, profileSign F X * character S X) / 2^n

theorem character_flip (S X T : Finset (Fin n)) :
    character S (flip X T) = character S X * character S T := by
  unfold character
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hx : i ∈ X <;> by_cases ht : i ∈ T <;> simp [flip, hx, ht]

/-- Summing the products over all frequencies factors coordinate by coordinate. -/
theorem character_orthogonal (X Y : Finset (Fin n)) :
    (∑ S, character S X * character S Y) = if X = Y then (2:ℚ)^n else 0 := by
  let f (i : Fin n) := (if i ∈ X then (-1:ℚ) else 1) * (if i ∈ Y then (-1:ℚ) else 1)
  have hprod : (∑ S, character S X * character S Y) = ∏ i, (1 + f i) := by
    rw [prod_one_add, powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    simp only [f, prod_mul_distrib, character]
  rw [hprod]
  by_cases h : X = Y
  · subst Y
    have he (i : Fin n) : 1 + f i = 2 := by
      by_cases hi : i ∈ X <;> norm_num [f, hi]
    simp [he]
  · rw [ite_eq_right h]
    have hne : ¬ ∀ i, i ∈ X ↔ i ∈ Y := fun ht => h (Finset.ext ht)
    obtain ⟨i, hi⟩ := not_forall.mp hne
    apply prod_eq_zero (mem_univ i)
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp_all [f]

private theorem scaled_walsh (F : ℕ → Bool) (S : Finset (Fin n)) :
    (2:ℚ)^n * walsh F S = ∑ X, profileSign F X * character S X := by
  unfold walsh
  field_simp

/-- Fourier inversion, including n = 0. -/
theorem walsh_inversion (F : ℕ → Bool) (X : Finset (Fin n)) :
    (∑ S, walsh F S * character S X) = profileSign F X := by
  apply mul_left_cancel₀ (by positivity : (2:ℚ)^n ≠ 0)
  rw [mul_sum]
  calc
    _ = ∑ S, ∑ Y, profileSign F Y * (character S Y * character S X) := by
      refine sum_congr rfl fun S _ => ?_
      rw [← mul_assoc, scaled_walsh, sum_mul]
      simp only [mul_assoc]
    _ = _ := by
      rw [sum_comm, sum_eq_single X]
      · rw [← mul_sum, character_orthogonal, ite_eq_left rfl, mul_comm]
      · intro Y _ hy
        rw [← mul_sum, character_orthogonal, ite_eq_right hy, mul_zero]
      · intro h
        exact (h (mem_univ X)).elim

/-- The change probability for a fixed set of flipped coordinates is
the Fourier mass of the characters that change sign under this flip. -/
theorem changes_walsh (F : ℕ → Bool) (T : Finset (Fin n)) :
    (changes F T : ℚ) = (2:ℚ)^n *
      ∑ S, (1 - character S T) / 2 * (walsh F S)^2 := by
  have hterm (S : Finset (Fin n)) :
      (2:ℚ)^n * ((1 - character S T) / 2 * (walsh F S)^2) =
        ∑ X, (walsh F S * character S X - walsh F S * character S (flip X T)) *
          profileSign F X / 2 := by
    calc
      _ = ((2:ℚ)^n * walsh F S) * ((1 - character S T) * walsh F S / 2) := by ring
      _ = _ := by
        rw [scaled_walsh, sum_mul]
        refine sum_congr rfl fun X _ => ?_
        rw [character_flip]
        ring
  calc
    _ = ∑ X, (profileSign F X - profileSign F (flip X T)) * profileSign F X / 2 := by
      rw [changes, powerset_univ, ← sum_boole]
      refine sum_congr rfl fun X _ => ?_
      cases hx : F X.card <;> cases hy : F (flip X T).card <;>
        norm_num [profileSign, hx, hy]
    _ = _ := by
      rw [mul_sum]
      simp_rw [hterm]
      rw [sum_comm]
      refine sum_congr rfl fun X _ => ?_
      rw [← sum_div, ← sum_mul, sum_sub_distrib, walsh_inversion, walsh_inversion]

private theorem sign_hit (S T : Finset (Fin n)) (hT : T.card ≤ 2) :
    (1 - character S T) / 2 = if (S ∩ T).card = 1 then (1:ℚ) else 0 := by
  have h : (S ∩ T).card ≤ 2 := (card_le_card inter_subset_right).trans hT
  unfold character
  rw [prod_ite_mem S T (fun _ => (-1:ℚ)), prod_const]
  have hc : (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 ∨ (S ∩ T).card = 2 := by omega
  rcases hc with h | h | h <;> norm_num [h]

/-- Sum the change counts over all sets of one or two flipped bits.
The multiplicity of each frequency is the number of flip sets hitting
that frequency in exactly one coordinate. -/
theorem jointCount_walsh (F : ℕ → Bool) (hs : s = 1 ∨ s = 2) :
    (jointCount F n s : ℚ) = (2:ℚ)^n * ∑ S : Finset (Fin n),
      (S.card : ℚ) * ((n - S.card).choose (s-1) : ℚ) * (walsh F S)^2 := by
  rw [jointCount, Nat.cast_sum]
  simp_rw [changes_walsh]
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_mul, ← Nat.cast_mul, ← odd_count hs S, ← sum_boole]
  congr 1
  refine sum_congr rfl fun T hT => sign_hit S T ?_
  rw [(mem_powersetCard.mp hT).2]
  omega

private theorem sensitivity_walsh (F : ℕ → Bool) (hs : s = 1 ∨ s = 2) (hn : s ≤ n) :
    sensitivity F n s = (n:ℚ) / (n.choose s : ℚ) * ∑ S : Finset (Fin n),
      (S.card : ℚ) * ((n - S.card).choose (s-1) : ℚ) * (walsh F S)^2 := by
  rw [sensitivity, Nat.cast_mul, jointCount_walsh F hs]
  have hc : (n.choose s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  field_simp

/-- Average sensitivity is the first spectral moment of the sign profile. -/
theorem sensitivity_walsh_one (F : ℕ → Bool) (hn : 1 ≤ n) :
    sensitivity F n 1 = ∑ S : Finset (Fin n), (S.card : ℚ) * (walsh F S)^2 := by
  have hn' : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sensitivity_walsh F (Or.inl rfl) hn, Nat.choose_one_right, div_self hn']
  simp

/-- Flipping two distinct coordinates annihilates the parity frequency. -/
theorem sensitivity_walsh_two (F : ℕ → Bool) (hn : 2 ≤ n) :
    sensitivity F n 2 = ∑ S : Finset (Fin n),
      (2 * (S.card : ℚ) * ((n:ℚ) - S.card) / ((n:ℚ)-1)) * (walsh F S)^2 := by
  have hn' : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn₁ : (n:ℚ) - 1 ≠ 0 := by
    have : (2:ℚ) ≤ n := by exact_mod_cast hn
    linarith
  rw [sensitivity_walsh F (Or.inr rfl) hn, Nat.cast_choose_two, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have hS : S.card ≤ n := by simpa using card_le_univ S
  rw [show (2:ℕ)-1 = 1 by decide, Nat.choose_one_right, Nat.cast_sub hS]
  field_simp

end PHCC.Influence

end PartFourier


/-! ## Headline -/
section PartHeadline

namespace PHCC
open Filter

/-- The two classifications of Theorem 2, with both size bounds made explicit. -/
theorem symmetric_lifts {X Y : Type} [Fintype X] {g : X → Y → Bool}
    (hg : DependsOnBoth g) {s p : ℕ} (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime)
    (geo2 : Geometry 2) (geo3 : Geometry 3) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) :
    (QRect 0 g F ↔ PolyRect 0 g F) ∧ (PolyRect 0 g F ↔ ShortPeriod F s) ∧
    (QRect p g F ↔ PrimePeriod F s p) := by
  have h := polynomial_classification hg hs hx geo2 geo3 F
  exact ⟨(ph_classification hg hs hx geo2 geo3 F).trans h.symm, h,
    modular_classification hg hs hx hp geo F⟩

/-- The abstract's first equivalence, followed by the spectral test. -/
theorem intersection_classification (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    (intersection F ∈ PHcc ↔ PolyQuery 0 F) ∧
    (intersection F ∈ PHcc ↔ ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop,
      (2:ℚ)^n * (∑ S : Finset (Fin n), (S.card : ℚ) * (Influence.walsh (F n) S)^2) ≤
        (2:ℚ)^(b n)) := by
  refine ⟨(query_ph_lifting geo2 geo3).symm,
    (sensitivity_classification and_dep (.inl rfl) and_type geo2 geo3 F).trans ?_⟩
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  exact eventually_congr ((eventually_ge_atTop 1).mono fun n hn => by
    rw [Influence.sensitivity_walsh_one (F n) hn])

/-- The abstract's modular equivalence for intersection. -/
theorem intersection_modular {p : ℕ} (hp : p.Prime) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) :
    (QRect p Bool.and F ↔ QQuery p F) ∧ (QRect p Bool.and F ↔ PLDegree p F) :=
  ⟨(query_mod_lifting hp geo).symm, and_degree_iff hp geo F⟩

end PHCC

end PartHeadline


/-! ## SecondLevel -/
section PartSecondLevel

/-!
# Second-level communication predicates

A witness chooses one family of forbidden rectangles. It succeeds when
the input pair belongs to none of the rectangles in that family.
-/

namespace PHCC
open Filter

def Sigma2At {X Y : Type} (b : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V)
    (A : U → V → X → Bool) (B : U → V → Y → Bool),
    Fintype.card U ≤ 2^b ∧ Fintype.card V ≤ 2^b ∧
      ∀ x y, f x y = true ↔ ∃ a, ∀ v, ¬ (A a v x = true ∧ B a v y = true)

def Sigma2cc : Set Language := {L |
  ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop, Sigma2At (b n) (L n)}

def Pi2cc : Set Language := {L | (fun n x y => !(L n x y)) ∈ Sigma2cc}

variable {X Y : Type} {b b' : ℕ} {f : X → Y → Bool}

theorem Sigma2At.widen (h : Sigma2At b f) (h' : b ≤ b') : Sigma2At b' f := by
  obtain ⟨U, V, u, v, A, B, hU, hV, hf⟩ := h
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h'
  exact ⟨U, V, u, v, A, B, hU.trans hpow, hV.trans hpow, hf⟩

/-- One negation on each rectangle, an AND, and an OR implemented by De Morgan. -/
theorem Sigma2At.to_rc (h : Sigma2At b f) : RC 0 (2^b) 5 f := by
  obtain ⟨U, V, u, v, A, B, hU, hV, hf⟩ := h
  let G (a : U) (w : V) (x : X) (y : Y) := !(A a w x && B a w y)
  have hg (a : U) (w : V) : RC 0 (2^b) 1 (G a w) :=
    RC.neg (RC.rect 0 (A a w) (B a w))
  have hc := Upper.anyOf hU (fun a x y => decide (∀ w, G a w x y = true))
    (fun a => RC.conj hV (G a) (hg a))
  convert hc using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [hf, decide_eq_true_eq, G]
  refine exists_congr fun a => forall_congr' fun w => ?_
  cases A a w x <;> cases B a w y <;> simp

theorem sigma2_subset_ph : Sigma2cc ⊆ PHcc := by
  rintro L ⟨c, hc, h⟩
  refine ⟨5, c, hc, ?_⟩
  filter_upwards [h] with n hn
  exact hn.to_rc

theorem pi2_subset_ph : Pi2cc ⊆ PHcc := by
  intro L h
  obtain ⟨d, c, hc, hh⟩ := sigma2_subset_ph (show (fun n x y => !(L n x y)) ∈ Sigma2cc from h)
  refine ⟨d+1, c, hc, ?_⟩
  filter_upwards [hh] with n hn
  simpa using RC.neg hn

/-- For each pair of quantified messages, deterministic verifier transcripts
form a partition into rectangles. Each rectangle has a fixed output bit.
The three parameters bound the message lengths and the transcript length. -/
def PartitionVerifierAt {X Y : Type} (u v t : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (U V T : Type) (_ : Fintype U) (_ : Fintype V) (_ : Fintype T)
      (A : U → V → T → X → Bool) (B : U → V → T → Y → Bool)
      (out : U → V → T → Bool),
    Fintype.card U ≤ 2^u ∧ Fintype.card V ≤ 2^v ∧ Fintype.card T ≤ 2^t ∧
    (∀ a w x y, ∃! i, A a w i x = true ∧ B a w i y = true) ∧
    ∀ x y, f x y = true ↔ ∃ a, ∀ w, ∃ i,
      A a w i x = true ∧ B a w i y = true ∧ out a w i = true

/-- The universal message may name a rejecting transcript. Accepting
transcripts are replaced by empty rectangles. -/
theorem PartitionVerifierAt.to_sigma2 {u v t : ℕ} (h : PartitionVerifierAt u v t f) :
    Sigma2At (max u (v+t)) f := by
  obtain ⟨U, V, T, hU, hV, hT, A, B, out, hu, hv, ht, hpart, hf⟩ := h
  let F (a : U) (wi : V × T) (x : X) := A a wi.1 wi.2 x && !(out a wi.1 wi.2)
  let G (a : U) (wi : V × T) (y : Y) := B a wi.1 wi.2 y
  refine ⟨U, V × T, hU, inferInstance, F, G,
    hu.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)), ?_, ?_⟩
  · rw [Fintype.card_prod]
    refine (Nat.mul_le_mul hv ht).trans ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  · intro x y
    rw [hf]
    refine exists_congr fun a => ?_
    constructor
    · rintro hacc ⟨w,i⟩ ⟨hi,hj⟩
      obtain ⟨j, hA, hB, hout⟩ := hacc w
      have ha : A a w i x = true := by
        simp only [F, Bool.and_eq_true] at hi
        exact hi.1
      have he : i = j := (hpart a w x y).unique ⟨ha, hj⟩ ⟨hA, hB⟩
      subst i
      simp [F, hout] at hi
    · intro hs w
      obtain ⟨i, ⟨hi,hj⟩, _⟩ := hpart a w x y
      refine ⟨i, hi, hj, ?_⟩
      cases ho : out a w i with
      | true => rfl
      | false => exact (hs (w,i) ⟨by simp [F,hi,ho], hj⟩).elim

/-- In the opposite direction the two players reveal their local
membership bits. The four possible transcripts form a partition. -/
theorem Sigma2At.to_partition (h : Sigma2At b f) : PartitionVerifierAt b b 2 f := by
  obtain ⟨U, V, hU, hV, A, B, hu, hv, hf⟩ := h
  let F (a : U) (w : V) (i : Bool × Bool) (x : X) := decide (i.1 = A a w x)
  let G (a : U) (w : V) (i : Bool × Bool) (y : Y) := decide (i.2 = B a w y)
  let out (_ : U) (_ : V) (i : Bool × Bool) := !(i.1 && i.2)
  refine ⟨U, V, Bool × Bool, hU, hV, inferInstance, F, G, out, hu, hv,
    by simp, ?_, ?_⟩
  · intro a w x y
    refine ⟨(A a w x, B a w y), by simp [F,G], ?_⟩
    rintro ⟨i,j⟩ hij
    simpa [F,G] using hij
  · intro x y
    rw [hf]
    refine exists_congr fun a => forall_congr' fun w => ?_
    simp only [Prod.exists, F, G, out, decide_eq_true_eq]
    cases A a w x <;> cases B a w y <;> simp

/-- Polylogarithmic bounds absorb the extra transcript bits. -/
theorem sigma2_iff_partition (L : Language) :
    L ∈ Sigma2cc ↔ ∃ u v t : ℕ → ℕ, PL u ∧ PL v ∧ PL t ∧
      ∀ᶠ n in atTop, PartitionVerifierAt (u n) (v n) (t n) (L n) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c,c,_,hc,hc,PL.const 2,?_⟩
    filter_upwards [h] with n hn
    exact hn.to_partition
  · rintro ⟨u,v,t,hu,hv,ht,h⟩
    refine ⟨_, hu.add (hv.add ht), ?_⟩
    filter_upwards [h] with n hn
    exact hn.to_sigma2.widen (by omega)

end PHCC

end PartSecondLevel


/-! ## ParallelNP -/
section PartParallelNP

/-!
# A nonadaptive batch of nondeterministic communication queries

A bit is the answer to one fixed list of at most 2^b rectangles. All
queries are fixed before the inputs are seen. The final Boolean decoder
is arbitrary and sees only the answer vector. The two second-level
protocols below do not use the geometric hypotheses.
-/
namespace PHCC
open Filter

/-- The two budgets count queries and bits per witness, respectively. -/
def BatchNPAt {X Y : Type} (q b : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (I W : Type) (_ : Fintype I) (_ : Fintype W)
    (A : I → W → X → Bool) (B : I → W → Y → Bool)
    (ans : X → Y → I → Bool) (D : (I → Bool) → Bool),
    Fintype.card I ≤ q ∧ Fintype.card W ≤ 2^b ∧
    (∀ x y i, ans x y i = true ↔ ∃ w, A i w x = true ∧ B i w y = true) ∧
    (∀ x y, D (ans x y) = f x y)

/-- An arbitrary Boolean function of polylogarithmically many nonadaptive
NP communication tests, each with polylogarithmic witness length. -/
def ParallelNPcc : Set Language :=
  {L | ∃ q b : ℕ → ℕ, PL q ∧ PL b ∧ ∀ᶠ n in atTop, BatchNPAt (q n) (b n) (L n)}

namespace BatchNPAt
variable {q b : ℕ} {X Y : Type} {f : X → Y → Bool}

theorem complement (h : BatchNPAt q b f) : BatchNPAt q b (fun x y => !(f x y)) := by
  obtain ⟨I,W,hI,hW,A,B,ans,D,hq,hb,ha,hd⟩ := h
  exact ⟨I,W,hI,hW,A,B,ans,fun z => !(D z),hq,hb,ha,
    fun x y => congrArg Bool.not (hd x y)⟩

/-- A single existential message records a witness for each yes and
a blank for each no. A universal message checks either player's local
consistency, or challenges one no by supplying a query and a witness. -/
theorem sigma2 (h : BatchNPAt q b f) : Sigma2At ((q+1)*(b+1)) f := by
  classical
  obtain ⟨I,W,hI,hW,A,B,ans,D,hq,hb,ha,hd⟩ := h
  let U := I → Option W
  let V := Bool ⊕ (I × W)
  let claim (u : U) := fun i => (u i).isSome
  let left (u : U) (x : X) : Prop :=
    D (claim u) = true ∧ ∀ i w, u i = some w → A i w x = true
  let right (u : U) (y : Y) : Prop :=
    ∀ i w, u i = some w → B i w y = true
  let rejectA (u : U) (v : V) (x : X) : Bool :=
    match v with
    | .inl true => decide (¬ left u x)
    | .inl false => true
    | .inr (i,w) => decide (u i = none) && A i w x
  let rejectB (u : U) (v : V) (y : Y) : Bool :=
    match v with
    | .inl true => true
    | .inl false => decide (¬ right u y)
    | .inr (i,w) => B i w y
  have ok (u : U) (x : X) (y : Y) :
      (∀ v, ¬ (rejectA u v x = true ∧ rejectB u v y = true)) ↔
      left u x ∧ right u y ∧ ∀ i, u i = none → ans x y i ≠ true := by
    constructor
    · intro hv
      refine ⟨by simpa [rejectA,rejectB] using hv (.inl true),
        by simpa [rejectA,rejectB] using hv (.inl false), ?_⟩
      intro i hi ht
      obtain ⟨w,hl,hr⟩ := (ha x y i).mp ht
      exact hv (.inr (i,w)) ⟨by simp [rejectA,hi,hl],hr⟩
    · rintro ⟨hl,hr,hn⟩ (z|⟨i,w⟩)
      · cases z <;> simp [rejectA,rejectB,hl,hr]
      · intro hz
        have hpair : u i = none ∧ A i w x = true := by simpa [rejectA] using hz.1
        exact hn i hpair.1 ((ha x y i).mpr ⟨w,hpair.2,hz.2⟩)
  refine ⟨U,V,inferInstance,inferInstance,rejectA,rejectB,?_,?_,?_⟩
  · simp only [U,Fintype.card_fun,Fintype.card_option]
    rw [Nat.mul_comm (q+1),Nat.pow_mul]
    have h1 : Fintype.card W + 1 ≤ 2^(b+1) := by
      have hp : 0 < 2^b := by positivity
      rw [pow_succ]; omega
    exact (Nat.pow_le_pow_left h1 _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  · simp only [V,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod]
    have hp : 1 ≤ 2^b := by exact Nat.one_le_pow b 2 (by decide)
    calc
      2 + Fintype.card I * Fintype.card W ≤ 2 + q * 2^b :=
        Nat.add_le_add_left (Nat.mul_le_mul hq hb) _
      _ ≤ (q + 2) * 2^b := by rw [Nat.add_mul]; omega
      _ ≤ 2^(q+1) * 2^b := by
        apply Nat.mul_le_mul_right
        exact Nat.lt_two_pow_self
      _ ≤ 2^((q+1)*(b+1)) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; nlinarith)
  · intro x y
    constructor
    · intro hf
      have witness (i : I) : ∃ z : Option W,
          z.isSome = ans x y i ∧ ∀ w, z = some w → A i w x = true ∧ B i w y = true := by
        cases hv : ans x y i with
        | false => exact ⟨none,rfl,by simp⟩
        | true =>
          obtain ⟨w,hl,hr⟩ := (ha x y i).mp hv
          exact ⟨some w,rfl,by simpa using And.intro hl hr⟩
      choose u hu hw using witness
      have heq : claim u = ans x y := funext hu
      refine ⟨u,(ok u x y).mpr ⟨⟨by rw [heq,hd,hf],fun i w hi => (hw i w hi).1⟩,
        fun i w hi => (hw i w hi).2,?_⟩⟩
      intro i hi
      rw [← hu i,hi]; exact (by decide : false ≠ true)
    · rintro ⟨u,hv⟩
      obtain ⟨⟨hout,hl⟩,hr,hn⟩ := (ok u x y).mp hv
      have heq : claim u = ans x y := by
        funext i
        cases hi : u i with
        | none => simp [claim,hi,Bool.eq_false_iff.mpr (hn i hi)]
        | some w =>
          have hyes := (ha x y i).mpr ⟨w,hl i w hi,hr i w hi⟩
          simp [claim,hi,hyes]
      rw [← hd,← heq]; exact hout
end BatchNPAt

theorem parallel_subset_second : ParallelNPcc ⊆ Sigma2cc ∩ Pi2cc := by
  rintro L ⟨q,b,hq,hb,hc⟩
  have hcost := (hq.add (PL.const 1)).mul (hb.add (PL.const 1))
  exact ⟨⟨_,hcost,hc.mono fun _ hn => hn.sigma2⟩,
      ⟨_,hcost,hc.mono fun _ hn => hn.complement.sigma2⟩⟩

end PHCC

end PartParallelNP


/-! ## ThresholdNP -/
section PartThresholdNP

/-!
# Exact nonadaptive threshold queries on intersection size

Both tails have short rectangle certificates. For the lower tail a certificate
identifies positions where both inputs are one. For the upper tail each selected
position carries a bit naming a party whose input is zero there.
-/

namespace PHCC
open Finset

def answers (u n : ℕ) (x y : Bits n) (i : Bool × Fin u) : Bool :=
  decide (i.2.val + 1 ≤ if i.1 then bitOverlap x y else n - bitOverlap x y)

namespace ThresholdNP

variable {u n : ℕ}

private abbrev Witness (u n : ℕ) := Fin u → Option (Fin n × Bool)

private def selected (w : Witness u n) : Finset (Fin n) :=
  univ.filter (fun j => ∃ i c, w i = some (j,c))

private def checkA (b x c : Bool) : Bool := if b then x else !x || c
private def checkB (b y c : Bool) : Bool := if b then y else !y || !c

private theorem local_complete : ∀ b x y : Bool, (x && y) = b →
    checkA b x x = true ∧ checkB b y x = true := by decide

private theorem local_sound : ∀ b x y c : Bool, checkA b x c = true →
    checkB b y c = true → (x && y) = b := by decide

private def A (i : Bool × Fin u) (w : Witness u n) (x : Bits n) : Bool :=
  decide (i.2.val + 1 ≤ (selected w).card ∧
    ∀ l j c, w l = some (j,c) → checkA i.1 (x j) c = true)

private def B (i : Bool × Fin u) (w : Witness u n) (y : Bits n) : Bool :=
  decide (∀ l j c, w l = some (j,c) → checkB i.1 (y j) c = true)

private theorem count (x y : Bits n) (b : Bool) :
    (if b then bitOverlap x y else n - bitOverlap x y) =
      #(univ.filter fun j => (x j && y j) = b) := by
  cases b with
  | true => exact Upper.weight_card Bool.and x y
  | false =>
    change n - gadgetWeight Bool.and x y = _
    rw [← Upper.weight_neg, Upper.weight_card]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter]
    cases x j <;> cases y j <;> simp

private theorem complete (x y : Bits n) (i : Bool × Fin u)
    (h : i.2.val + 1 ≤ #(univ.filter fun j => (x j && y j) = i.1)) :
    ∃ w, A i w x = true ∧ B i w y = true := by
  obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin u) by
      rw [Fintype.card_coe, Fintype.card_fin, hcard]; omega)
  let tag := fun j : ↥S => some (j.val, x j.val)
  let w : Witness u n := Function.extend e tag (fun _ => none)
  have hsel : S ⊆ selected w := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, e ⟨j,hj⟩, x j,
      e.injective.extend_apply tag (fun _ => none) ⟨j,hj⟩⟩
  have checks (l : Fin u) (j : Fin n) (c : Bool) (hl : w l = some (j,c)) :
      checkA i.1 (x j) c = true ∧ checkB i.1 (y j) c = true := by
    by_cases hmem : ∃ k, e k = l
    · obtain ⟨k,rfl⟩ := hmem
      unfold w at hl
      rw [e.injective.extend_apply] at hl
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hl)
      exact local_complete _ _ _ (mem_filter.mp (hsub k.property)).2
    · unfold w at hl
      rw [Function.extend_apply' _ _ _ hmem] at hl
      cases hl
  exact ⟨w, decide_eq_true ⟨hcard.ge.trans (card_le_card hsel),
    fun l j c hl => (checks l j c hl).1⟩, decide_eq_true
      (fun l j c hl => (checks l j c hl).2)⟩

private theorem sound (x y : Bits n) (i : Bool × Fin u)
    (w : Witness u n) (ha : A i w x = true) (hb : B i w y = true) :
    i.2.val + 1 ≤ #(univ.filter fun j => (x j && y j) = i.1) := by
  simp only [A, B, decide_eq_true_eq] at ha hb
  refine ha.1.trans (card_le_card ?_)
  intro j hj
  obtain ⟨_, l, c, hl⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_univ _, local_sound _ _ _ c (ha.2 l j c hl) (hb l j c hl)⟩

end ThresholdNP

open ThresholdNP in
/-- A single witness alphabet suffices for all 2u nonadaptive queries.
Unused slots are empty, and duplicates count only once. -/
theorem threshold_queries (n u : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (A B : Bool × Fin u → W → Bits n → Bool),
      Fintype.card W ≤ (2*n+2)^u ∧ ∀ x y i, answers u n x y i = true ↔
        ∃ w, A i w x = true ∧ B i w y = true := by
  refine ⟨Witness u n, inferInstance, A, B, ?_, ?_⟩
  · simp only [Witness, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_le_pow_left (by omega) u
  · intro x y i
    simp only [answers, decide_eq_true_eq, count]
    exact ⟨complete x y i, fun ⟨w,ha,hb⟩ => sound x y i w ha hb⟩

end PHCC

end PartThresholdNP


/-! ## AnswerDecode -/
section PartAnswerDecode

/-!
# Decoding the answers to the two families of threshold queries

If two inputs agree on all answers, their intersection sizes are equal
or both sizes lie in the constant central interval. Thus the decoder may
accept exactly the answer vectors attained by accepting inputs.
-/

namespace PHCC

private theorem threshold_agreement {w z u : ℕ}
    (h : ∀ i : Fin u, (i.val + 1 ≤ w ↔ i.val + 1 ≤ z)) :
    w = z ∨ (u ≤ w ∧ u ≤ z) := by
  by_cases hm : min w z < u
  · have ht := h ⟨min w z, hm⟩
    simp only at ht
    omega
  omega

private theorem answers_sound {n u : ℕ} (F : ℕ → Bool) (hc : Central F n u 1)
    {x y x' y' : Bits n} (h : answers u n x y = answers u n x' y') :
    Lift Bool.and F n x y = Lift Bool.and F n x' y' := by
  have lo := threshold_agreement (u := u) (w := bitOverlap x y) (z := bitOverlap x' y')
    (fun i => by simpa only [answers, ite_true, decide_eq_decide] using congrFun h (true, i))
  have hi := threshold_agreement (u := u) (w := n - bitOverlap x y) (z := n - bitOverlap x' y')
    (fun i => by simpa [answers] using congrFun h (false, i))
  have middle : ∀ j, u ≤ j → j + u ≤ n → F j = F u := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rfl
    | succ j hj ih =>
      intro hj'
      exact (hc j hj hj').symm.trans (ih (by omega))
  change F (bitOverlap x y) = F (bitOverlap x' y')
  have hxy := overlap_le x y
  have hxy' := overlap_le x' y'
  by_cases he : bitOverlap x y = bitOverlap x' y'
  · rw [he]
  exact (middle _ (by omega) (by omega)).trans (middle _ (by omega) (by omega)).symm

/-- A single nonadaptive decoder works for every input at this length. -/
theorem threshold_decoder {n u : ℕ} (F : ℕ → Bool) (hc : Central F n u 1) :
    ∃ D : ((Bool × Fin u) → Bool) → Bool,
      ∀ x y : Bits n, D (answers u n x y) = Lift Bool.and F n x y := by
  classical
  refine ⟨fun a => decide (∃ x y : Bits n, answers u n x y = a ∧
    Lift Bool.and F n x y = true), ?_⟩
  intro x y
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨x', y', ha, hF⟩
    exact (answers_sound F hc ha).symm.trans hF
  · exact fun h => ⟨x, y, rfl, h⟩

end PHCC

end PartAnswerDecode


/-! ## MaxInfluence -/
section PartMaxInfluence

/-!
# Maximum coordinate influence

All coordinates have the same change count for a symmetric profile.
Thus average sensitivity is n times the maximum coordinate influence.
The extra factor n is absorbed in the polylogarithmic exponent.
-/

namespace PHCC

open Filter Finset

namespace Influence

/-- Maximum of the actual single-coordinate change counts, normalized by
the size of the Boolean cube. The supremum of an empty family of counts is zero. -/
def maxInfluence (F : ℕ → Bool) (n : ℕ) : ℚ :=
  (((univ : Finset (Fin n)).sup fun i => changes F {i} : ℕ) : ℚ) / 2^n

theorem maxInfluence_zero (F : ℕ → Bool) : maxInfluence F 0 = 0 := by
  simp [maxInfluence]

theorem maxInfluence_nonneg (F : ℕ → Bool) (n : ℕ) : 0 ≤ maxInfluence F n := by
  unfold maxInfluence
  positivity

theorem maxInfluence_eq (F : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    maxInfluence F n = 2 * (layerSum F n 1 : ℚ) / 2^n := by
  have h (i : Fin n) : changes F {i} = 2 * layerSum F n 1 := by
    simpa using changes_eq F {i} (Or.inl (card_singleton i))
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  unfold maxInfluence
  simp_rw [h]
  rw [sup_const hne, Nat.cast_mul, Nat.cast_ofNat]

/-- For a symmetric function the maximum is attained by every coordinate. -/
theorem sensitivity_eq_mul_max (F : ℕ → Bool) (n : ℕ) :
    sensitivity F n 1 = (n:ℚ) * maxInfluence F n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sensitivity]
  apply mul_left_cancel₀ (by positivity : (2:ℚ)^n ≠ 0)
  rw [sensitivity_eq F (Or.inl rfl) hn, maxInfluence_eq F hn]
  field_simp

end Influence

/-- The maximum single-coordinate influence is at most 2^(-n+polylog n). -/
def SmallMaxInfluence (F : ℕ → ℕ → Bool) : Prop :=
  ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop,
    (2:ℚ)^n * Influence.maxInfluence (F n) n ≤ (2:ℚ)^(b n)

theorem smallMaxInfluence_iff (F : ℕ → ℕ → Bool) :
    SmallMaxInfluence F ↔ ShortPeriod F 1 := by
  rw [shortPeriod_iff_sensitivity F (Or.inl rfl)]
  constructor
  · rintro ⟨b, hb, h⟩
    refine ⟨_, PL.base.add hb, ?_⟩
    filter_upwards [h] with n hn
    have hlog : (n:ℚ) ≤ 2^(Nat.log 2 n + 2) := by
      have hnat : n ≤ 2^(Nat.log 2 n + 2) :=
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast hnat
    rw [Influence.sensitivity_eq_mul_max, mul_left_comm, pow_add]
    exact mul_le_mul hlog hn
      (mul_nonneg (by positivity) (Influence.maxInfluence_nonneg _ _)) (by positivity)
  · rintro ⟨b, hb, h⟩
    refine ⟨b, hb, ?_⟩
    filter_upwards [h, eventually_ge_atTop 1] with n hn hpos
    rw [Influence.sensitivity_eq_mul_max, mul_left_comm] at hn
    exact (le_mul_of_one_le_left
      (mul_nonneg (by positivity) (Influence.maxInfluence_nonneg _ _))
      (by exact_mod_cast hpos : (1:ℚ) ≤ n)).trans hn

end PHCC

end PartMaxInfluence


/-! ## InfluenceGrowth -/
section PartInfluenceGrowth

/-!
# Binary logarithms in the influence criterion

For n ≥ 4, the shifted discrete logarithm lies between the real binary
logarithm and its square. This suffices to compare all fixed powers.
-/

namespace PHCC
open Filter

private theorem log_sandwich {n : ℕ} (hn : 4 ≤ n) :
    Real.logb 2 (n:ℝ) ≤ ((Nat.log 2 n + 2 : ℕ) : ℝ) ∧
    ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ (Real.logb 2 (n:ℝ))^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlow : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 (n:ℝ) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) hn').mpr
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have htwo : (2:ℝ) ≤ Real.logb 2 (n:ℝ) := by
    have h : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    exact (show (2:ℝ) ≤ Nat.log 2 n by exact_mod_cast h).trans hlow
  constructor
  · apply (Real.logb_le_iff_le_rpow (by norm_num) hn').mpr
    rw [Real.rpow_natCast]
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (show (Nat.log 2 n).succ ≤ Nat.log 2 n + 2 by omega))
    exact_mod_cast h
  · push_cast
    nlinarith

private theorem scaled_iff_real (x : ℚ) (n b : ℕ) :
    (2:ℚ)^n * x ≤ (2:ℚ)^b ↔ (x:ℝ) ≤ (2:ℝ)^(-(n:ℝ)+(b:ℝ)) := by
  rw [add_comm, ← sub_eq_add_neg, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    Real.rpow_natCast, Real.rpow_natCast, le_div_iff₀ (by positivity), mul_comm (x:ℝ)]
  norm_cast

/-- The discrete scaled bound equals the real-exponential criterion with
a fixed power of the ordinary binary logarithm. -/
theorem small_iff_real (F : ℕ → ℕ → Bool) :
    SmallMaxInfluence F ↔ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      (Influence.maxInfluence (F n) n : ℝ) ≤
        (2:ℝ) ^ (-(n:ℝ) + (Real.logb 2 (n:ℝ)) ^ C) := by
  constructor
  · rintro ⟨b,⟨k,hk⟩,hb⟩
    refine ⟨2*k,?_⟩
    filter_upwards [hk,hb,eventually_ge_atTop 4] with n hk' hb' hn
    apply ((scaled_iff_real _ _ _).mp hb').trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply add_le_add_right
    rw [pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (log_sandwich hn).2 k)
    exact_mod_cast hk'
  · rintro ⟨C,hC⟩
    refine ⟨_,PL.base.pow C,?_⟩
    filter_upwards [hC,eventually_ge_atTop 4] with n h hn
    apply (scaled_iff_real _ _ _).mpr
    apply h.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply add_le_add_right
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast (by omega : 1 ≤ n))) (log_sandwich hn).1 C

/-- Strictly larger than every fixed logarithmic-power threshold,
eventually for each such power. -/
def LargeMaxInfluence (F : ℕ → ℕ → Bool) : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, (2:ℝ) ^ (-(n:ℝ) + (Real.logb 2 (n:ℝ)) ^ C) <
    (Influence.maxInfluence (F n) n : ℝ)

theorem large_not_small {F : ℕ → ℕ → Bool} (h : LargeMaxInfluence F) :
    ¬ SmallMaxInfluence F := by
  intro hs
  obtain ⟨C,hC⟩ := (small_iff_real F).mp hs
  obtain ⟨n,hl,hu⟩ := ((h C).and hC).exists
  exact hl.not_ge hu

end PHCC

end PartInfluenceGrowth


/-! ## Collapse -/
section PartCollapse

/-!
# Corollary 3. Maximum influence and the second level

The threshold protocol, including its quantitative bound, is unconditional.
The use of tensor geometry is isolated in the converse from PH membership.
-/
namespace PHCC
open Filter

/-- Ask the u positive thresholds at each end. A certificate has at most
u slots. Each slot needs a coordinate and a bit naming one player, or a
distinguished blank value. -/
theorem threshold_batch {n u : ℕ} (F : ℕ → Bool) (hc : Central F n u 1) :
    BatchNPAt (2*u) (u*(Nat.log 2 n+2)) (Lift Bool.and F n) := by
  obtain ⟨W,hW,A,B,hw,ha⟩ := threshold_queries n u
  obtain ⟨D,hd⟩ := threshold_decoder F hc
  refine ⟨Bool × Fin u,W,inferInstance,hW,A,B,answers u n,D,by simp,?_,ha,hd⟩
  rw [Nat.mul_comm u,Nat.pow_mul]
  apply hw.trans
  apply Nat.pow_le_pow_left
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [Nat.pow_succ]
  omega

/-- The maximum number of bits in either of the two message blocks. -/
def levelTwoCost (n u : ℕ) := (2*u+1)*(u*(Nat.log 2 n+2)+1)

/-- The two protocols are valid even for the empty input or zero trim. -/
theorem threshold_protocols {n u : ℕ} (F : ℕ → Bool) (hc : Central F n u 1) :
    Sigma2At (levelTwoCost n u) (Lift Bool.and F n) ∧
    Sigma2At (levelTwoCost n u) (fun x y => !(Lift Bool.and F n x y)) := by
  have h := threshold_batch F hc
  exact ⟨h.sigma2,h.complement.sigma2⟩

/-- An explicit O(u² log(2n)) bound on each message for positive trim. -/
theorem levelTwoCost_le (n u : ℕ) (hu : 1 ≤ u) :
    levelTwoCost n u ≤ 9*u^2*(Nat.log 2 n+1) := by
  have h : u*(Nat.log 2 n+2)+1 ≤ 3*u*(Nat.log 2 n+1) := by
    nlinarith [Nat.zero_le (u * Nat.log 2 n)]
  apply (Nat.mul_le_mul (by omega : 2*u+1 ≤ 3*u) h).trans
  exact le_of_eq (by ring)

/-- In either protocol, two final local membership bits suffice after
the two quantified blocks. -/
theorem threshold_verifiers {n u : ℕ} (F : ℕ → Bool) (hc : Central F n u 1) :
    PartitionVerifierAt (levelTwoCost n u) (levelTwoCost n u) 2 (Lift Bool.and F n) ∧
    PartitionVerifierAt (levelTwoCost n u) (levelTwoCost n u) 2
      (fun x y => !(Lift Bool.and F n x y)) := by
  obtain ⟨hp,hn⟩ := threshold_protocols F hc
  exact ⟨hp.to_partition,hn.to_partition⟩

theorem central_parallel {F : ℕ → ℕ → Bool} (h : ShortPeriod F 1) :
    intersection F ∈ ParallelNPcc := by
  obtain ⟨u,hu,hc⟩ := h
  exact ⟨_,_,(PL.const 2).mul hu,hu.mul PL.base,
    hc.mono fun n hn => threshold_batch (F n) hn⟩

/-- The upper-bound direction requires no geometric premise. -/
theorem small_influence_second {F : ℕ → ℕ → Bool} (h : SmallMaxInfluence F) :
    intersection F ∈ Sigma2cc ∩ Pi2cc :=
  parallel_subset_second (central_parallel ((smallMaxInfluence_iff F).mp h))

/-- The parallel query formulation is equivalent to PH on these lifts. -/
theorem parallel_intersection_iff (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    intersection F ∈ ParallelNPcc ↔ intersection F ∈ PHcc :=
  ⟨fun h => sigma2_subset_ph (parallel_subset_second h).1,
   fun h => central_parallel ((intersection_iff geo2 geo3 F).mp h)⟩

/-- A member of either second-level class already belongs to PH. On
symmetric intersections PH supplies protocols for both the function
and its complement. -/
theorem second_level_iff (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    intersection F ∈ Sigma2cc ∩ Pi2cc ↔ intersection F ∈ PHcc :=
  ⟨fun h => sigma2_subset_ph h.1,
   fun h => parallel_subset_second ((parallel_intersection_iff geo2 geo3 F).mpr h)⟩

/-- The precise real-valued small-influence condition is an eventual
inequality for one fixed power of the binary logarithm. -/
theorem maximum_influence_iff (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    (∃ C : ℕ, ∀ᶠ n : ℕ in atTop, (Influence.maxInfluence (F n) n : ℝ) ≤
      (2:ℝ)^(-(n:ℝ)+(Real.logb 2 (n:ℝ))^C)) ↔ intersection F ∈ PHcc :=
  (small_iff_real F).symm.trans
    ((smallMaxInfluence_iff F).trans (intersection_iff geo2 geo3 F).symm)

/-- The high-influence clause of Corollary 3. -/
theorem large_influence_outside_ph (geo2 : Geometry 2) (geo3 : Geometry 3)
    {F : ℕ → ℕ → Bool} (h : LargeMaxInfluence F) : intersection F ∉ PHcc :=
  fun hph => large_not_small h ((smallMaxInfluence_iff F).mpr ((intersection_iff geo2 geo3 F).mp hph))

/-- The eventual lower bound is stronger than exclusion of a circuit family.
Keep F at precisely those lengths with a small circuit, setting the remaining
profiles to zero. This gives a family in PH. Its small-influence bound
rules out every sufficiently large retained length. -/
theorem large_influence_escapes_every_depth (geo2 : Geometry 2) (geo3 : Geometry 3)
    {F : ℕ → ℕ → Bool} (h : LargeMaxInfluence F) (d : ℕ) (b : ℕ → ℕ) (hb : PL b) :
    ∀ᶠ n in atTop, ¬ RC 0 (2^(b n)) d (intersection F n) := by
  classical
  let easy (n : ℕ) := RC 0 (2^(b n)) d (intersection F n)
  let G (n : ℕ) := if easy n then F n else fun _ => false
  have hG : intersection G ∈ PHcc := by
    refine ⟨d,b,hb,Eventually.of_forall fun n => ?_⟩
    change RC 0 (2^(b n)) d (Lift Bool.and (G n) n)
    by_cases he : easy n
    · rw [show G n = F n from ite_eq_left he]
      exact he
    · rw [show G n = fun _ => false from ite_eq_right he]
      exact RC.rect d (fun _ => false) (fun _ => false)
  obtain ⟨C,hC⟩ := (maximum_influence_iff geo2 geo3 G).mpr hG
  filter_upwards [hC,h C] with n hsmall hlarge
  intro he
  rw [show G n = F n from ite_eq_left (show easy n from he)] at hsmall
  exact hlarge.not_ge hsmall

/-- Corollary 3 as printed. The first three conjuncts give the adjacent
equivalences in the display. The fourth is the strict high-influence clause. -/
theorem corollary_3 (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    ((∃ C : ℕ, ∀ᶠ n : ℕ in atTop, (Influence.maxInfluence (F n) n : ℝ) ≤
        (2:ℝ)^(-(n:ℝ)+(Real.logb 2 (n:ℝ))^C)) ↔ PolyQuery 0 F) ∧
    (PolyQuery 0 F ↔ intersection F ∈ Sigma2cc ∩ Pi2cc) ∧
    (intersection F ∈ Sigma2cc ∩ Pi2cc ↔ intersection F ∈ PHcc) ∧
    ((∀ C : ℕ, ∀ᶠ n : ℕ in atTop, (2:ℝ)^(-(n:ℝ)+(Real.logb 2 (n:ℝ))^C) <
        (Influence.maxInfluence (F n) n : ℝ)) → intersection F ∉ PHcc) := by
  have hordinary : PolyQuery 0 F ↔ intersection F ∈ PHcc := query_ph_lifting geo2 geo3
  have hsecond := second_level_iff geo2 geo3 F
  exact ⟨(maximum_influence_iff geo2 geo3 F).trans hordinary.symm,
    hordinary.trans hsecond.symm,hsecond,large_influence_outside_ph geo2 geo3⟩

end PHCC

end PartCollapse


/-! ## Joint -/
section PartJoint

/-! Low-rank simultaneous estimators. A single good set works for every
postprocessing of the output. Tensoring the two rank decompositions
permits arbitrary joint decoding with no charge for the output alphabet. -/

namespace PHCC
open scoped Classical

variable {X Y K : Type} [Fintype X] [Fintype Y] [Field K]

def Joint (K : Type) [Field K] (d k : ℕ) (V : X → Y → ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (R : ℕ) (M : I → Matrix X Y K) (v : I → ℕ)
      (G : X × Y → Prop), Fintype.card I * R ≤ 2^d ∧ (∀ i, (M i).rank ≤ R) ∧
    (2^k * (∑ z, if G z then 0 else 1) ≤ Fintype.card (X × Y)) ∧
    ∀ z, G z → ∀ f : ℕ → K, (∑ i, f (v i) * M i z.1 z.2) = f (V z.1 z.2)

variable {V W U : X → Y → ℕ} {d d' k k' : ℕ}

lemma Joint.weaken (h : Joint K d k V) (hd : d ≤ d') (hk : k' ≤ k) :
    Joint K d' k' V := by
  obtain ⟨I,i,R,M,v,G,hc,hr,he,hg⟩ := h
  refine ⟨I,i,R,M,v,G,hc.trans (Nat.pow_le_pow_right (by decide) hd),hr,?_,hg⟩
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)).trans he

lemma Joint.map₂ (h : Joint K d (k+1) V) (h' : Joint K d' (k+1) W)
    (g : ℕ → ℕ → ℕ) : Joint K (d+d') k (fun x y => g (V x y) (W x y)) := by
  obtain ⟨I,i,R,M,v,G,hc,hr,he,hg⟩ := h
  obtain ⟨J,j,S,N,w,H,hc',hr',he',hg'⟩ := h'
  refine ⟨I × J, inferInstance, R*S,
    fun a => Matrix.of fun x y => M a.1 x y * N a.2 x y,
    fun a => g (v a.1) (w a.2), fun z => G z ∧ H z, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, mul_mul_mul_comm, pow_add]
    exact Nat.mul_le_mul hc hc'
  · exact fun a => (rk_pointwise_mul _ _).trans (Nat.mul_le_mul (hr _) (hr' _))
  · have h : (∑ z, @ite ℕ (G z ∧ H z) (Classical.propDecidable _) 0 1) ≤
        (∑ z, if G z then 0 else 1) + ∑ z, if H z then 0 else 1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ => by by_cases a : G z <;> by_cases b : H z <;> simp [a,b]
    apply (Nat.mul_le_mul_left (2^k) h).trans
    rw [Nat.mul_add]
    rw [pow_succ, mul_right_comm] at he he'
    omega
  · intro z hz f
    simp only [Fintype.sum_prod_type, Matrix.of_apply]
    rw [← hg z hz.1 (fun a => f (g a (W z.1 z.2)))]
    apply Finset.sum_congr rfl
    intro a _
    rw [← hg' z hz.2 (fun b => f (g (v a) b)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring

lemma Joint.correct {P : X × Y → Prop} [DecidablePred P]
    (h : Joint K d (k+1) V)
    (he : 2^(k+1) * (∑ z, if P z then 0 else 1) ≤ Fintype.card (X × Y))
    (hg : ∀ z : X × Y, P z → V z.1 z.2 = W z.1 z.2) :
    Joint K d k W := by
  obtain ⟨I,i,R,M,v,G,hc,hr,hf,hm⟩ := h
  refine ⟨I,i,R,M,v,fun z => G z ∧ P z,hc,hr,?_,fun z hz f => ?_⟩
  · have h : (∑ z, @ite ℕ (G z ∧ P z) (Classical.propDecidable _) 0 1) ≤
        (∑ z, if G z then 0 else 1) + ∑ z, if P z then 0 else 1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ => by by_cases a : G z <;> by_cases b : P z <;> simp [a,b]
    apply (Nat.mul_le_mul_left (2^k) h).trans
    rw [Nat.mul_add]
    rw [pow_succ, mul_right_comm] at he hf
    omega
  · rw [hm z hz.1, hg z hz.2]

lemma Joint.masks [DecidableEq K] (h : Joint K d k V) (q : ℕ) :
    ∃ M : ℕ → Matrix X Y K, (∀ r, r < q → (M r).rank ≤ 2^d) ∧
      2^k * (∑ z : X × Y, if (∀ r : Fin q,
        M r.val z.1 z.2 = if V z.1 z.2 = r.val then 1 else 0) then 0 else 1) ≤
      Fintype.card (X × Y) := by
  obtain ⟨I,i,R,M,v,G,hc,hr,hf,hm⟩ := h
  let a : ℕ → ℕ → K := fun r w => if w = r then 1 else 0
  refine ⟨fun r => Matrix.of fun x y => ∑ b, a r (v b) * M b x y,
    fun r _ => (rk_sum M (fun b => a r (v b)) R hr).trans hc, ?_⟩
  apply le_trans _ hf
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : G z
  · split
    · exact Nat.zero_le _
    · rename_i hn
      exact (hn (fun r => hm z hz (a r.val))).elim
  · rw [ite_eq_right hz]
    split <;> omega

end PHCC

end PartJoint


/-! ## CountCost -/
section PartCountCost

/-! Integer budgets for recursive grouping and sampling. The coefficient
of the square root in the modular estimate is independent of the block
size. The much larger constant in the exact estimate is paid on a
geometrically smaller number of digits. -/
namespace PHCC.Count

def width (B d : ℕ) := d+2*B+4
def scale (p : ℕ) := 262144*p^2
def E (p B d n k : ℕ) := width B d * scale p * Nat.sqrt (n*k)
def M (B d n k q : ℕ) := width B d * q + (d+1)*Nat.sqrt (n*k)/4096
def gap (p B : ℕ) := 4096 * (scale p + p) * (3*B+4)

theorem bigBlock (p : ℕ) : ∃ B : ℕ, 8 ≤ B ∧ 4 * gap p B ^ 2 ≤ 2^B := by
  let u := 4096*(scale p + p)
  let D := 64*(u+1)
  have hd : 64 ≤ D := by unfold D; omega
  have hg : 2*gap p (8*D) ≤ D^2 := by
    change 2*(u*(3*(8*D)+4)) ≤ D^2
    unfold D
    nlinarith
  have hp : D ≤ 2^D := (Nat.lt_two_pow_self).le
  refine ⟨8*D, by omega, ?_⟩
  calc
    4 * gap p (8*D) ^ 2 = (2*gap p (8*D))^2 := by ring
    _ ≤ (D^2)^2 := Nat.pow_le_pow_left hg _
    _ ≤ ((2^D)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp _) _
    _ ≤ 2^(8*D) := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

variable {p n k d B q : ℕ}

lemma sqrt_shrink {m t z : ℕ} (h : z^2*(m*t) ≤ n*k) :
    z * Nat.sqrt (m*t) ≤ Nat.sqrt (n*k) := by
  rw [Nat.le_sqrt, mul_mul_mul_comm, ← sq z]
  exact (Nat.mul_le_mul_left _ (Nat.sqrt_le _)).trans h

lemma smaller_group (hB : 8 ≤ B) (hn : 2^B < n) :
    n/2^B + 1 < n ∧ n ≤ (n/2^B + 1)*2^B ∧ (n/2^B + 1)*2^B ≤ 2*n := by
  have hb : 256 ≤ 2^B := Nat.pow_le_pow_right (n := 2) (by decide) hB
  have ha := Nat.div_mul_le_self n (2^B)
  have hc := Nat.mul_le_mul_left (n/2^B) hb
  have hd := Nat.mod_add_div n (2^B)
  rw [mul_comm (2^B)] at hd
  rw [Nat.add_mul,one_mul]
  have := Nat.mod_lt n (show 0 < 2^B by positivity)
  omega

lemma grouped (hp : 2 ≤ p) (hk : 1 ≤ k) (hn : 2^B < n) (hb : 8 ≤ B)
    (hB : 4 * gap p B ^ 2 ≤ 2^B) (d a : ℕ) :
    E p B (d+B) (n/2^B+1) (k+1) +
    M B (p*(d+B)) (n/2^B+1) (k+1) (p^a) ≤ M B d n k (p^(a+1)) := by
  let n' := n/2^B+1
  have hq : width B (p*(d+B)) * p^a ≤ width B d * p^(a+1) := by
    rw [pow_succ', ← mul_assoc]
    apply Nat.mul_le_mul_right
    unfold width
    nlinarith
  have hs : gap p B * Nat.sqrt (n'*(k+1)) ≤ Nat.sqrt (n*k) := by
    apply sqrt_shrink
    have hc : n' * 2^B ≤ 2*n := (smaller_group hb hn).2.2
    have hx := Nat.mul_le_mul_left n' hB
    have hy := Nat.mul_le_mul (hx.trans hc) (by omega : k+1 ≤ 2*k)
    nlinarith only [hy]
  have hc : width B (d+B)*scale p + (p*(d+B)+1) ≤
      (d+1)*((scale p + p)*(3*B+4)) := by
    unfold width
    nlinarith [Nat.zero_le (B*d*scale p), Nat.zero_le (B*d*p)]
  have hw : width B (d+B)*scale p*Nat.sqrt (n'*(k+1)) +
      (p*(d+B)+1)*Nat.sqrt (n'*(k+1)) ≤ (d+1)*Nat.sqrt (n*k)/4096 := by
    rw [← add_mul, Nat.le_div_iff_mul_le (by decide)]
    apply le_trans _ (Nat.mul_le_mul_left (d+1) hs)
    apply (Nat.mul_le_mul_right 4096 (Nat.mul_le_mul_right _ hc)).trans
    unfold gap
    exact le_of_eq (by ring)
  unfold E M
  unfold n' at hw
  omega

lemma s_pos (hn : 1 ≤ n) (hk : 1 ≤ k) : 1 ≤ Nat.sqrt (n*k) := by
  rw [Nat.le_sqrt]
  exact Nat.mul_pos hn hk

lemma small (hp : 2 ≤ p) (hn : n < 256) (hn' : 1 ≤ n) (hk : 1 ≤ k)
    (hq : q ≤ p*(n*p+1)) (B d : ℕ) :
    M B d n k q ≤ E p B d n k := by
  have hq' : q+1 ≤ scale p := by
    unfold scale
    nlinarith [Nat.mul_le_mul_right (p*p) hn.le]
  have hs := s_pos hn' hk
  have hd : d+1 ≤ width B d := by unfold width; omega
  have hc := Nat.mul_le_mul_right (Nat.sqrt (n*k)) hd
  have hu := Nat.mul_le_mul_left (width B d) (Nat.mul_le_mul_right (Nat.sqrt (n*k)) hq')
  have hv := Nat.mul_le_mul_left (width B d*q) hs
  unfold M E
  simp only [add_mul,one_mul,mul_add,←mul_assoc] at hu
  omega

lemma sampled (hp : 2 ≤ p) (hk : 1 ≤ k) (hq : q ≤ p*(2^14*p*Nat.sqrt (n*k)+1))
    (hn : 1 ≤ n) (B d : ℕ) :
    M B d n (k+2) q + E p B d (n/256) (k+2) ≤ E p B d n k := by
  have hs := s_pos hn hk
  have hq' : 2*(q+4*Nat.sqrt (n*k)) ≤ scale p * Nat.sqrt (n*k) := by
    unfold scale
    nlinarith [Nat.mul_le_mul_right (Nat.sqrt (n*k)) (show 4 ≤ p^2 by nlinarith),
      Nat.mul_le_mul_left p hs, Nat.mul_le_mul_right (Nat.sqrt (n*k))
        (show p ≤ p^2 by nlinarith)]
  have hs' : 2 * Nat.sqrt (n/256*(k+2)) ≤ Nat.sqrt (n*k) := by
    apply sqrt_shrink
    nlinarith only [Nat.mul_le_mul (Nat.div_mul_le_self n 256) (show k+2 ≤ 3*k by omega)]
  have ht : Nat.sqrt (n*(k+2)) ≤ 4 * Nat.sqrt (n*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have hu := Nat.lt_succ_sqrt (n*k)
    simp only [Nat.succ_eq_add_one] at hu
    nlinarith [Nat.sqrt_le (n*(k+2)), Nat.mul_le_mul_left n (show k+2 ≤ 3*k by omega)]
  have hd : d+1 ≤ width B d := by unfold width; omega
  have ht' := Nat.mul_le_mul hd ht
  have h₁ := Nat.mul_le_mul_left (width B d) hq'
  have h₂ := Nat.mul_le_mul_left (width B d*scale p) hs'
  unfold M E
  simp only [mul_add,←mul_assoc] at h₁
  rw [← mul_assoc, mul_comm _ 2, mul_assoc] at h₂
  nlinarith only [h₁, h₂, ht', Nat.div_le_self ((d+1)*Nat.sqrt (n*(k+2))) 4096]

end PHCC.Count

end PartCountCost


/-! ## TailMod -/
section PartTailMod

/-!
# Exact modular indicators on the Boolean cube

For q = p^a the binomial coefficient (z choose q-1), viewed modulo p,
is the indicator of the last residue class modulo q. A constant shift of
the upper argument selects any other residue with the same degree bound.
-/

namespace PHCC

theorem Deg.rename {m n d : ℕ} {K : Type} [CommRing K] {f : Bits m → K}
    (hf : Deg d f) (e : Fin m → Fin n) :
    Deg d (fun x : Bits n => f (fun i => x (e i))) := by
  induction hf with
  | const c => exact Deg.const c
  | var i => exact Deg.var (e i)
  | add _ _ ha hb => exact Deg.add ha hb
  | mul _ _ ha hb => exact Deg.mul ha hb
  | mono h _ ih => exact Deg.mono h ih

theorem Deg.sum {n d : ℕ} {K ι : Type} [CommRing K] [Fintype ι]
    (f : ι → Bits n → K) (hf : ∀ i, Deg d (f i)) :
    Deg d (fun x => ∑ i, f i x) := by
  classical
  suffices hs : ∀ s : Finset ι, Deg d (fun x => ∑ i ∈ s, f i x) from hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Deg.mono (Nat.zero_le d) (Deg.const (n := n) (0 : K))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using Deg.add (hf i) ih

namespace TailMod

/-- Pascal's identity adds a Boolean variable to the upper argument. -/
private theorem choose_deg {K : Type} [CommRing K] {n : ℕ}
    (s : Finset (Fin n)) (c k : ℕ) :
    Deg k (fun x : Bits n => (((∑ i ∈ s, (x i).toNat) + c).choose k : K)) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using Deg.mono (Nat.zero_le k) (Deg.const (n := n) (c.choose k : K))
  | @insert i s hi ih =>
    cases k with
    | zero => simpa using Deg.const (n := n) (1 : K)
    | succ k =>
      have h := Deg.mul (ih k) (Deg.var i)
      convert Deg.add h (ih (k+1)) using 1
      funext x
      rw [Finset.sum_insert hi, Nat.add_assoc]
      cases x i with
      | false => simp
      | true => simp [Nat.add_comm 1, Nat.choose_succ_succ]

/-- Lucas's theorem discards the digits of z above the first a positions
whenever k has at most a base-p digits. -/
theorem truncate (p : ℕ) [Fact p.Prime] (a z k : ℕ) (hk : k < p^a) :
    z.choose k ≡ (z % p^a).choose k [MOD p] := by
  have hp : p.Prime := Fact.out
  induction a generalizing z k with
  | zero =>
    have h : k = 0 := by simpa using hk
    simp [h, Nat.ModEq]
  | succ a ih =>
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := z) (k := k)).trans ?_
    refine Nat.ModEq.trans ?_
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := z % p^(a+1)) (k := k)).symm
    rw [Nat.pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
    exact Nat.ModEq.mul_left _ (ih _ _ ((Nat.div_lt_iff_lt_mul hp.pos).mpr
      (by rwa [← Nat.pow_succ])))

theorem shifted_residue {q : ℕ} (hq : 0 < q) (z j : ℕ) :
    (z + (q-1-j%q)) % q = q-1 ↔ z % q = j % q := by
  have hj := Nat.mod_lt j hq
  have h : j%q + (q-1-j%q) = q-1 := by omega
  trans (z + (q-1-j%q) ≡ j%q + (q-1-j%q) [MOD q])
  · unfold Nat.ModEq
    rw [h, Nat.mod_eq_of_lt (by omega : q-1 < q)]
  · constructor
    · intro hz
      simpa only [Nat.ModEq, Nat.mod_mod] using Nat.ModEq.add_right_cancel' _ hz
    · intro hz
      apply Nat.ModEq.add_right
      simpa only [Nat.ModEq, Nat.mod_mod] using hz

end TailMod

/-- Any residue indicator modulo a prime power q has exact polynomial
representation of degree at most q-1 on the Boolean cube. -/
theorem deg_mod_indicator_pred (p : ℕ) [Fact p.Prime] (n a j : ℕ) :
    Deg (p^a-1) (fun x : Bits n => if (∑ i, (x i).toNat) % p^a = j % p^a
      then (1 : ZMod p) else 0) := by
  have hp : p.Prime := Fact.out
  have hq : 0 < p^a := pow_pos hp.pos _
  convert TailMod.choose_deg (K := ZMod p) (Finset.univ : Finset (Fin n))
    (p^a - 1 - j % p^a) (p^a - 1) using 1
  funext x
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (TailMod.truncate p a _ _ (by omega))]
  split
  · rename_i h
    rw [(TailMod.shifted_residue hq _ _).mpr h, Nat.choose_self, Nat.cast_one]
  · rename_i h
    have hne := mt (TailMod.shifted_residue hq _ _).mp h
    have hh := Nat.mod_lt ((∑ i, (x i).toNat) + (p^a-1-j%p^a)) hq
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem deg_mod_indicator (p : ℕ) [Fact p.Prime] (n a j : ℕ) :
    Deg (p^a) (fun x : Bits n => if (∑ i, (x i).toNat) % p^a = j % p^a
      then (1 : ZMod p) else 0) :=
  Deg.mono (Nat.sub_le _ _) (deg_mod_indicator_pred p n a j)

end PHCC

end PartTailMod


/-! ## CarryRank -/
section PartCarryRank

namespace PHCC

def BinCost {X Y : Type} [Fintype X] [Fintype Y] (K : Type) [Field K] (d : ℕ)
    (V : X → Y → ℕ) : Prop :=
  ∀ j : ℕ, (Matrix.of fun x y => ((V x y).choose j : K)).rank ≤ 2^(d*j)


open Finset

section Addition

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem bin_const (K : Type) [Field K] (d v : ℕ) :
    BinCost (X:=X) (Y:=Y) K d (fun _ _ => v) := by
  intro j
  have h := rk_rect (fun _ : X => (v.choose j : K)) (fun _ : Y => (1:K))
  simp only [mul_one] at h
  exact h.trans (Nat.one_le_pow _ _ (by decide))

/-- Vandermonde's sum has j+1 terms, each of rank at most 2^(d*j).
The elementary bound j+1 ≤ 2^j charges one extra bit per binomial degree. -/
theorem bin_add (K : Type) [Field K] {d : ℕ} {V W : X → Y → ℕ}
    (hV : BinCost K d V) (hW : BinCost K d W) :
    BinCost K (d+1) (fun x y => V x y + W x y) := by
  intro j
  let U := antidiagonal j
  let A (i : ℕ) : Matrix X Y K := Matrix.of fun x y => ((V x y).choose i : K)
  let B (i : ℕ) : Matrix X Y K := Matrix.of fun x y => ((W x y).choose i : K)
  let C (i : ↥U) := Matrix.of fun x y => A i.val.1 x y * B i.val.2 x y
  have hr (i : ↥U) : (C i).rank ≤ 2^(d*j) := by
    have hi : i.val.1 + i.val.2 = j := mem_antidiagonal.mp i.property
    refine (rk_pointwise_mul (A i.val.1) (B i.val.2)).trans
      ((Nat.mul_le_mul (hV _) (hW _)).trans ?_)
    rw [← pow_add, ← Nat.left_distrib, hi]
  have h := rk_sum C (fun _ => 1) _ hr
  have he : (Matrix.of fun x y => ((V x y + W x y).choose j : K)) =
      (Matrix.of fun x y => ∑ i : ↥U, (1:K) * C i x y) := by
    ext x y
    simp only [Matrix.of_apply, Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul, one_mul,
      C,A,B]
    exact (sum_coe_sort U (fun i => ((V x y).choose i.1:K)*((W x y).choose i.2:K))).symm
  rw [he]
  apply h.trans
  rw [Fintype.card_coe, Finset.Nat.card_antidiagonal, Nat.succ_mul d j, pow_add, mul_comm (j+1)]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self

private theorem bin_subset (K : Type) [Field K] {n d : ℕ}
    (V : Fin n → X → Y → ℕ) (h : ∀ i, BinCost K d (V i))
    (B : ℕ) (S : Finset (Fin n)) (hn : #S ≤ 2^B) :
    BinCost K (d+B) (fun x y => ∑ i ∈ S, V i x y) := by
  induction B generalizing S with
  | zero =>
    rw [pow_zero] at hn
    by_cases he : #S = 0
    · rw [card_eq_zero.mp he]
      simpa using bin_const (X:=X) (Y:=Y) K d 0
    · obtain ⟨i,rfl⟩ := card_eq_one.mp (show #S = 1 by omega)
      simpa using h i
  | succ B ih =>
    rw [pow_succ] at hn
    obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq (min_le_right (2^B) #S)
    have ha : #(S \ T) ≤ 2^B := by rw [card_sdiff_of_subset hT, hcard]; omega
    have hb : #T ≤ 2^B := hcard.trans_le (min_le_left _ _)
    have hh := bin_add K (ih _ ha) (ih _ hb)
    simp only [sum_sdiff hT] at hh
    exact hh

theorem bin_group (K : Type) [Field K] {n B d : ℕ}
    (V : Fin n → X → Y → ℕ) (hn : n ≤ 2^B) (h : ∀ i, BinCost K d (V i)) :
    BinCost K (d+B) (fun x y => ∑ i, V i x y) :=
  bin_subset K V h B univ (by simpa using hn)

theorem bin_split (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {d : ℕ} {V : X → Y → ℕ} (h : BinCost K d V) :
    BinCost K d (fun x y => V x y % p) ∧ BinCost K (p*d) (fun x y => V x y / p) := by
  have hp := (Fact.out : p.Prime).pos
  constructor
  · intro j
    by_cases hj : j < p
    · have he (x : X) (y : Y) : ((V x y).choose j : K) = ((V x y % p).choose j : K) := by
        apply (CharP.natCast_eq_natCast K p).mpr
        have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=V x y) (k:=j) (p:=p)
        simpa [Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj] using hh
      simp only [← he]
      exact h j
    · have he (x : X) (y : Y) : (V x y % p).choose j = 0 :=
        Nat.choose_eq_zero_of_lt ((Nat.mod_lt _ hp).trans_le (le_of_not_gt hj))
      simp only [he,Nat.cast_zero]
      change (0 : Matrix X Y K).rank ≤ _
      rw [Matrix.rank_zero]
      exact Nat.zero_le _
  · intro j
    have he (x : X) (y : Y) : ((V x y).choose (p*j) : K) = ((V x y / p).choose j : K) := by
      apply (CharP.natCast_eq_natCast K p).mpr
      have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=V x y) (k:=p*j) (p:=p)
      simpa [Nat.mul_div_cancel_left _ hp] using hh
    simp only [← he]
    rw [mul_comm p d, mul_assoc]
    exact h (p*j)

/-- Group consecutive inputs in batches of at most 2^B, allowing empty
batches. In each batch split off one base-p digit. -/
theorem carry_group (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {n n' B d : ℕ} (V : Fin n → X → Y → ℕ) (hn : n ≤ n' * 2^B)
    (h : ∀ i, BinCost K d (V i)) :
    ∃ A U : Fin n' → X → Y → ℕ, (∀ i, BinCost K (d+B) (A i)) ∧
      (∀ i, BinCost K (p*(d+B)) (U i)) ∧ (∀ i x y, A i x y < p) ∧
      ∀ x y, (∑ i, V i x y) = (∑ i, A i x y) + p*(∑ i, U i x y) := by
  have hB : 0 < 2^B := by positivity
  let group (i : Fin n) : Fin n' :=
    ⟨i.val / 2^B,(Nat.div_lt_iff_lt_mul hB).mpr (i.isLt.trans_le hn)⟩
  let batch (j : Fin n') := univ.filter (fun i : Fin n => group i = j)
  have hcard (j : Fin n') : #(batch j) ≤ 2^B := by
    let rem (i : ↥(batch j)) : Fin (2^B) :=
      ⟨i.val.val % 2^B, Nat.mod_lt _ hB⟩
    have hinj : Function.Injective rem := by
      intro a b hab
      have h₁ := (mem_filter.mp a.property).2
      have h₂ := (mem_filter.mp b.property).2
      have hd : a.val.val / 2^B = b.val.val / 2^B :=
        congrArg Fin.val (h₁.trans h₂.symm)
      have hr : a.val.val % 2^B = b.val.val % 2^B := congrArg Fin.val hab
      apply Subtype.ext
      apply Fin.ext
      calc
        _ = _ := (Nat.mod_add_div a.val.val (2^B)).symm
        _ = _ := by rw [hd,hr,Nat.mod_add_div]
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective rem hinj
  let W (j : Fin n') (x : X) (y : Y) := ∑ i ∈ batch j, V i x y
  have hs (j : Fin n') : BinCost K (d+B) (W j) := bin_subset K V h B _ (hcard j)
  refine ⟨fun j x y => W j x y % p, fun j x y => W j x y / p,
    fun j => (bin_split K p (hs j)).1, fun j => (bin_split K p (hs j)).2,
    fun _ _ _ => Nat.mod_lt _ (Fact.out : p.Prime).pos, ?_⟩
  intro x y
  rw [mul_sum,← sum_add_distrib]
  simp only [Nat.mod_add_div]
  exact (sum_fiberwise univ group (fun i => V i x y)).symm

/-- Shift the requested residue into the last residue class and extract
its indicator with a single binomial coefficient. -/
theorem residue_rank (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {d q : ℕ} {V : X → Y → ℕ} (hq : ∃ a, q = p^a) (h : BinCost K d V) (r : ℕ) :
    (Matrix.of fun x y => if V x y % q = r then (1:K) else 0).rank ≤ 2^((d+1)*q) := by
  obtain ⟨a,rfl⟩ := hq
  have hp := (Fact.out : p.Prime).pos
  have hq : 0 < p^a := pow_pos hp _
  by_cases hr : r < p^a
  · let c := p^a-1-r%p^a
    have he (x : X) (y : Y) :
        (if V x y % p^a = r then (1:K) else 0) = ((V x y + c).choose (p^a-1) : K) := by
      have htr := TailMod.truncate p a (V x y + c) (p^a-1) (by omega)
      rw [(CharP.natCast_eq_natCast K p).mpr htr]
      have hs : (V x y + c) % p^a = p^a-1 ↔ V x y % p^a = r := by
        unfold c
        exact (TailMod.shifted_residue hq (V x y) r).trans (by rw [Nat.mod_eq_of_lt hr])
      split
      · rename_i hh
        rw [hs.mpr hh,Nat.choose_self,Nat.cast_one]
      · rename_i hh
        have hne := mt hs.mp hh
        have hlt := Nat.mod_lt (V x y + c) hq
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    simp only [he]
    exact (bin_add K h (bin_const K d c) (p^a-1)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  · have he (x : X) (y : Y) : V x y % p^a ≠ r :=
      ne_of_lt ((Nat.mod_lt _ hq).trans_le (le_of_not_gt hr))
    simp only [he,ite_false]
    change (0 : Matrix X Y K).rank ≤ _
    rw [Matrix.rank_zero]
    exact Nat.zero_le _

end Addition
end PHCC

end PartCarryRank


/-! ## FiniteTail -/
section PartFiniteTail

/-!
# A finite concentration bound for independent nonnegative digits

The uniform sample space consists of all functions from Fin M to Ω.
The inequality a² ≤ P a keeps the mean in the exponent, which matters
when only a small fraction of positions have a nonzero digit.
-/

namespace PHCC
open Finset Real

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {M P k : ℕ} {μ t : ℝ}

namespace FiniteTail

/-- The one-sample exponential estimate works for either sign of u. -/
private theorem digit (a : Ω → ℕ) (ha : ∀ i, a i ≤ P)
    (hμ : μ = (∑ i, (a i : ℝ)) / Fintype.card Ω) {u : ℝ} (hu : |u| * P ≤ 1) :
    (∑ i, exp (u * a i)) ≤ (Fintype.card Ω : ℝ) * exp ((u + u^2 * P) * μ) := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  have hsum := (eq_div_iff hcard).mp hμ
  calc
    _ ≤ ∑ i, ((u + u^2 * P) * a i + 1) := by
      refine sum_le_sum fun i _ => ?_
      have hi : (a i : ℝ) ≤ P := by exact_mod_cast ha i
      have hsmall : |u * a i| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ a i)]
        exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans hu
      have he := (abs_le.mp (abs_exp_sub_one_sub_id_le hsmall)).2
      have hv := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ u^2 * a i)
      linarith
    _ = (Fintype.card Ω : ℝ) * ((u + u^2 * P) * μ + 1) := by
      rw [sum_add_distrib, ← mul_sum, ← hsum, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _)

/-- The product of the one-sample sums is the sum over all sample sequences. -/
private theorem mgf (a : Ω → ℕ) (ha : ∀ i, a i ≤ P)
    (hμ : μ = (∑ i, (a i : ℝ)) / Fintype.card Ω) {u : ℝ} (hu : |u| * P ≤ 1) :
    (∑ w : Fin M → Ω, exp (u * ((∑ j, (a (w j) : ℝ)) - M * μ))) ≤
      Fintype.card (Fin M → Ω) * exp (M * μ * P * u^2) := by
  calc
    _ = ∑ w : Fin M → Ω, (∏ j, exp (u * a (w j))) / exp (u * (M * μ)) := by
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sub, exp_sub, mul_sum, exp_sum]
    _ = (∑ i, exp (u * a i))^M / exp (u * (M * μ)) := by
      rw [← sum_div, ← Fintype.prod_sum (fun (_ : Fin M) (i : Ω) => exp (u * a i)),
        prod_const, card_univ, Fintype.card_fin]
    _ ≤ ((Fintype.card Ω : ℝ) * exp ((u + u^2 * P) * μ))^M / exp (u * (M * μ)) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => exp_nonneg _) (digit a ha hμ hu) M)
        (exp_nonneg _)
    _ = _ := by
      rw [mul_pow, ← exp_natCast_mul, mul_div_assoc, ← exp_sub, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow]
      congr 2
      ring

/-- A two-sided indicator is bounded using the positive and negative
exponential moments together. -/
private theorem both (z t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (if t ≤ |z| then (1:ℝ) else 0) * exp (u*t) ≤ exp (u*z) + exp (-u*z) := by
  split
  · rename_i h
    rw [one_mul]
    rcases le_abs.mp h with h | h
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hu)).trans
        (le_add_of_nonneg_right (exp_nonneg _))
    · rw [neg_mul, ← mul_neg]
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hu)).trans
        (le_add_of_nonneg_left (exp_nonneg _))
  · rw [zero_mul]
    exact add_nonneg (exp_nonneg _) (exp_nonneg _)

/-- A finite exponential-moment bound at any admissible positive parameter. -/
private theorem chernoff (a : Ω → ℕ) (ha : ∀ i, a i ≤ P)
    (hμ : μ = (∑ i, (a i : ℝ)) / Fintype.card Ω) (t : ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hub : u * P ≤ 1) :
    (∑ w : Fin M → Ω,
      if t ≤ |(∑ j, (a (w j) : ℝ)) - M * μ| then (1:ℝ) else 0) /
      Fintype.card (Fin M → Ω) ≤ 2 * exp (M * μ * P * u^2 - u*t) := by
  let z (w : Fin M → Ω) := (∑ j, (a (w j) : ℝ)) - M * μ
  let N := (Fintype.card (Fin M → Ω) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have plus := mgf (M := M) a ha hμ (u := u) (by rwa [abs_of_nonneg hu])
  have minus := mgf (M := M) a ha hμ (u := -u) (by rwa [abs_neg, abs_of_nonneg hu])
  rw [neg_sq] at minus
  have hs := sum_le_sum (s := univ) fun w _ => both (z w) t hu
  rw [← sum_mul, sum_add_distrib] at hs
  rw [div_le_iff₀ hN]
  apply le_of_mul_le_mul_right _ (exp_pos (u*t))
  refine (hs.trans (add_le_add plus minus)).trans_eq ?_
  rw [exp_sub]
  field_simp
  ring

end FiniteTail

/-- Two-sided concentration for independent uniform draws, with replacement.
The effective variance scale is bounded by P times the expected total. -/
theorem finite_tail (a : Ω → ℕ) (ha : ∀ i, a i ≤ P) (hp : 0 < P) (hm : 0 < M)
    (hμ : μ = (∑ i, (a i : ℝ)) / Fintype.card Ω) (ht : 0 < t) :
    ((∑ w : Fin M → Ω,
      if t ≤ |(∑ j, (a (w j) : ℝ)) - M * μ| then 1 else 0 : ℕ) : ℝ) /
      Fintype.card (Fin M → Ω) ≤ 2 * exp (-(t^2 / (4 * P * (M * μ + t)))) := by
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hmμ : 0 ≤ M * μ := mul_nonneg (Nat.cast_nonneg _) hμ0
  have hpos : 0 < M * μ + t := add_pos_of_nonneg_of_pos hmμ ht
  let u := t / (2 * P * (M * μ + t))
  have hu : 0 < u := by unfold u; positivity
  have hub : u * P ≤ 1 := by
    unfold u
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right
      (show t ≤ 2 * (M * μ + t) by linarith) (Nat.cast_nonneg P : (0:ℝ) ≤ P)
    linarith
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine (FiniteTail.chernoff a ha hμ t hu.le hub).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply exp_le_exp.mpr
  calc
    _ ≤ (M * μ + t) * P * u^2 - u*t := by
      exact sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right ht.le) (Nat.cast_nonneg _)) (sq_nonneg u)) le_rfl
    _ = _ := by unfold u; field_simp; ring

/-- A convenient integer error budget. The number of bad samples times 2^k
does not exceed the size of the complete finite sample space. -/
theorem finite_tail_binary (a : Ω → ℕ) (ha : ∀ i, a i ≤ P) (hp : 0 < P) (hm : 0 < M)
    (hμ : μ = (∑ i, (a i : ℝ)) / Fintype.card Ω) (ht : 0 < t)
    (hk : 4 * (P:ℝ) * (M * μ + t) * ((k:ℝ)+1) ≤ t^2) :
    2^k * (∑ w : Fin M → Ω,
      if t ≤ |(∑ j, (a (w j) : ℝ)) - M * μ| then 1 else 0) ≤
        Fintype.card (Fin M → Ω) := by
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hpow : (2:ℝ)^(k+1) ≤ exp (t^2 / (4 * P * (M * μ + t))) := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) h2 (k+1)).trans ?_
    rw [← exp_natCast_mul, exp_le_exp, mul_one, Nat.cast_add, Nat.cast_one,
      le_div_iff₀ (by positivity), mul_comm]
    exact hk
  have hexp : 2 * exp (-(t^2 / (4 * P * (M * μ + t)))) ≤ 1 / (2:ℝ)^k := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity),
      one_mul, ← pow_succ']
    exact hpow
  have h := (finite_tail a ha hp hm hμ ht).trans hexp
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at h
  exact_mod_cast h

end PHCC

end PartFiniteTail


/-! ## RankSample -/
section PartRankSample

/-!
# Concentration for the rank argument

The sampling lemma chooses one list of coordinates for an entire matrix
by averaging over lists drawn with replacement. The overlap estimate counts
pairs of Boolean words by identifying them with words in a four-letter alphabet.
-/

namespace PHCC
open Finset

namespace RankSample

private theorem cast_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a:ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

private theorem scaled_dist {n : ℕ} (hn : 0 < n) (M A B : ℕ) :
    (Nat.dist (n*A) (M*B) : ℝ) =
      (n:ℝ) * |(A:ℝ) - (M:ℝ) * ((B:ℝ)/n)| := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : (n:ℝ)*A - M*B = n * ((A:ℝ) - (M:ℝ)*((B:ℝ)/n)) := by
    field_simp
  rw [cast_dist, Nat.cast_mul, Nat.cast_mul, he, abs_mul, abs_of_nonneg hn'.le]

/-- A crude upper bound suffices for the variance in the sampling step. -/
private theorem sample_budget {p M n k R : ℕ} {μ : ℝ} (hμ : μ ≤ p)
    (hmn : M ≤ n) (hk : 1 ≤ k) (hR : 0 < R) (hR' : n*k < (R+1)*(R+1))
    (hsmall : 16*R ≤ M) :
    4 * (p:ℝ) * (M * μ + ((16*p*R:ℕ):ℝ)) * (((k+2:ℕ):ℝ)+1) ≤
      ((16*p*R:ℕ):ℝ)^2 := by
  have hnk : n*k ≤ (2*R)*(2*R) :=
    hR'.le.trans (Nat.mul_le_mul (by omega) (by omega))
  have hM : M*(k+2+1) ≤ 16*(R*R) := by
    calc
      _ ≤ n*(4*k) := Nat.mul_le_mul hmn (by omega)
      _ = 4*(n*k) := by ring
      _ ≤ 4*((2*R)*(2*R)) := Nat.mul_le_mul_left _ hnk
      _ = _ := by ring
  have hnat : 4*p*(M*p+M*p)*(k+2+1) ≤ (16*p*R)^2 := by
    calc
      _ = 8*p^2*(M*(k+2+1)) := by ring
      _ ≤ 8*p^2*(16*(R*R)) := Nat.mul_le_mul_left _ hM
      _ ≤ _ := by ring_nf; omega
  have hT : 16*p*R ≤ M*p := by
    rw [show 16*p*R = 16*R*p by ring]
    exact Nat.mul_le_mul_right _ hsmall
  have hcap : (M:ℝ) * μ + ((16*p*R:ℕ):ℝ) ≤ (M:ℝ)*p + M*p :=
    add_le_add (mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg _)) (by exact_mod_cast hT)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by positivity))
    (by positivity)).trans ?_
  exact_mod_cast hnat

private theorem sample_point {n p M q k : ℕ} (a : Fin n → ℕ) (ha : ∀ i, a i < p)
    (hm : 0 < M) (hmn : M ≤ n) (hmn' : n ≤ 512*M) (hk : 1 ≤ k)
    (hq : 2^14*p*Nat.sqrt (n*k) ≤ q) :
    2^(k+2) * (∑ σ : Fin M → Fin n,
      if 2 * Nat.dist (n * ∑ i, a (σ i)) (M * ∑ i, a i) < M*q then 0 else 1) ≤
      Fintype.card (Fin M → Fin n) := by
  have hn : 0 < n := hm.trans_le hmn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (ha ⟨0, hn⟩)
  let R := Nat.sqrt (n*k)
  let T := 16*p*R
  have hR : 0 < R := Nat.le_sqrt.mpr (show 1*1 ≤ n*k by exact Nat.mul_pos hn hk)
  have hcap : 2*(n*T) ≤ M*q := by
    calc
      _ ≤ 2*((512*M)*T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmn')
      _ = M*(2^14*p*R) := by unfold T; ring
      _ ≤ M*q := Nat.mul_le_mul_left _ hq
  have hall : (∑ i, a i) ≤ n*p := by
    refine (sum_le_sum (s := univ) fun i _ => (ha i).le).trans ?_
    simp
  by_cases hsmall : 16*R ≤ M
  · let μ := (∑ i, (a i:ℝ)) / Fintype.card (Fin n)
    have hμ : μ ≤ p := by
      unfold μ
      rw [Fintype.card_fin, div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast hall
    have hT : (0:ℝ) < T := by unfold T; positivity
    have htail := finite_tail_binary a (fun i => (ha i).le) hp hm (μ := μ) rfl hT
      (sample_budget hμ hmn hk hR (Nat.lt_succ_sqrt _) hsmall)
    refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) htail
    intro σ _
    split
    · exact Nat.zero_le _
    · rename_i hbad
      have hd : n*T ≤ Nat.dist (n * ∑ i, a (σ i)) (M * ∑ i, a i) := by omega
      have he := Nat.cast_le (α := ℝ) |>.mpr hd
      rw [Nat.cast_mul, scaled_dist hn, Nat.cast_sum, Nat.cast_sum] at he
      have htail' := le_of_mul_le_mul_left he (by positivity : (0:ℝ) < n)
      unfold μ
      rw [Fintype.card_fin, ite_eq_left htail']
  · have hT : n*(M*p) < n*T := by
      apply Nat.mul_lt_mul_of_pos_left _ hn
      unfold T
      rw [show 16*p*R = 16*R*p by ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    have he (σ : Fin M → Fin n) :
        2 * Nat.dist (n * ∑ i, a (σ i)) (M * ∑ i, a i) < M*q := by
      have hs : (∑ i, a (σ i)) ≤ M*p := by
        refine (sum_le_sum (s := univ) fun i _ => (ha (σ i)).le).trans ?_
        simp
      have hx := Nat.mul_le_mul_left n hs
      have hy := Nat.mul_le_mul_left M hall
      rw [show M*(n*p) = n*(M*p) by ring] at hy
      unfold Nat.dist
      omega
    simp [he]

end RankSample

/-- One sample list works on all but a small fraction of matrix entries.
The list is chosen once, independently of the row and column. -/
theorem rank_sample {X Y : Type} [Fintype X] [Fintype Y] {n p M q k : ℕ}
    (V : Fin n → X → Y → ℕ) (hv : ∀ i x y, V i x y < p)
    (hm : 0 < M) (hmn : M ≤ n) (hmn' : n ≤ 512*M) (hk : 1 ≤ k)
    (hq : 2^14*p*Nat.sqrt (n*k) ≤ q) :
    ∃ σ : Fin M → Fin n, 2^(k+2) * (∑ z : X × Y,
      if 2 * Nat.dist (n * ∑ i, V (σ i) z.1 z.2) (M * ∑ i, V i z.1 z.2) < M*q
        then 0 else 1) ≤ Fintype.card (X × Y) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hm.trans_le hmn⟩⟩
  let bad (σ : Fin M → Fin n) (z : X × Y) :=
    if 2 * Nat.dist (n * ∑ i, V (σ i) z.1 z.2) (M * ∑ i, V i z.1 z.2) < M*q
      then 0 else 1
  have h (z : X × Y) :
      2^(k+2) * (∑ σ, bad σ z) ≤ Fintype.card (Fin M → Fin n) :=
    RankSample.sample_point (fun i => V i z.1 z.2) (fun i => hv i z.1 z.2)
      hm hmn hmn' hk hq
  have hsum : (∑ σ, 2^(k+2) * ∑ z, bad σ z) ≤
      ∑ _σ : Fin M → Fin n, Fintype.card (X × Y) := by
    rw [← mul_sum, sum_comm, mul_sum]
    refine (sum_le_sum (s := univ) fun z _ => h z).trans_eq ?_
    simp [mul_comm]
  obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨σ, hσ⟩

/-- A uniform pair of words has overlap concentrated around m/4.
Scaling by four makes the event an integer comparison without rounding. -/
theorem overlap_tail {m k L : ℕ} (hm : 4*L ≤ m) (hk : 64*m*(k+1) ≤ L^2)
    (hL : 1 ≤ L) :
    2^k * (∑ z : Bits m × Bits m,
      if Nat.dist (4*bitOverlap z.1 z.2) m ≤ 4*L then 0 else 1) ≤
      Fintype.card (Bits m × Bits m) := by
  let a (z : Bool × Bool) := 4 * (z.1 && z.2).toNat
  have ha : ∀ z, a z ≤ 4 := by
    rintro ⟨x,y⟩
    cases x <;> cases y <;> decide
  have hμ : (1:ℝ) = (∑ z, (a z : ℝ)) / Fintype.card (Bool × Bool) := by
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, a]
  have hnat : 4*4*(m*1+4*L)*(k+1) ≤ (4*L)^2 := by
    calc
      _ ≤ 4*4*(m+m)*(k+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ 64*m*(k+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ L^2 := hk
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
  have htail := finite_tail_binary (k := k) a ha (by decide) (by omega : 0 < m) hμ
    (by positivity : (0:ℝ) < ((4*L:ℕ):ℝ)) (by exact_mod_cast hnat)
  let e : (Fin m → Bool × Bool) ≃ Bits m × Bits m :=
    Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)
  rw [← Equiv.sum_comp e, ← Fintype.card_congr e]
  refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) htail
  intro w _
  split
  · exact Nat.zero_le _
  · rename_i hbad
    have hd : 4*L ≤ Nat.dist (4*bitOverlap (e w).1 (e w).2) m := by omega
    have he := Nat.cast_le (α := ℝ) |>.mpr hd
    have hsum : (∑ j, (a (w j) : ℝ)) = ((4*bitOverlap (e w).1 (e w).2:ℕ):ℝ) := by
      rw [← Nat.cast_sum, bitOverlap, mul_sum]
      rfl
    rw [RankSample.cast_dist] at he
    rw [hsum, mul_one, ite_eq_left he]

end PHCC

end PartRankSample


/-! ## JointCount -/
section PartJointCount

/-! Exact and modular counting in the low-rank model. The modular
recursion splits off the low base-p digits of sums over disjoint blocks.
The exact recursion combines an estimate from a subsample with a residue.
Both calls into smaller blocks are at strictly smaller input length. -/
namespace PHCC
namespace Count
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
variable {n d k B q : ℕ}

lemma flat (K : Type) [Field K] (X Y : Type) [Fintype X] [Fintype Y] (d k : ℕ) :
    Joint K d k (fun (_ : X) (_ : Y) => 0) := by
  refine ⟨Unit,inferInstance,1, fun _ => Matrix.of fun _ _ => 1,fun _ => 0,fun _ => True,
    by simp; exact Nat.one_le_two_pow, fun _ => rk_ones, by simp, ?_⟩
  intro z _ f
  simp

lemma direct (p : ℕ) [Fact p.Prime] [CharP K p] (V : Fin n → X → Y → ℕ)
    (hn : n ≤ 2^B) (h : ∀ i, BinCost K d (V i)) (a k : ℕ) :
    Joint K (M B d n k (p^a)) k (fun x y => (∑ i, V i x y) % p^a) := by
  let q := p^a
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  let W := fun x y => ∑ i, V i x y
  refine ⟨Fin q,inferInstance,2^((d+B+1)*q),fun r =>
    Matrix.of fun x y => if W x y % q = r.val then 1 else 0,
    Fin.val,fun _ => True, ?_,?_,by simp,?_⟩
  · rw [Fintype.card_fin]
    apply (Nat.mul_le_mul_right _ (show q ≤ 2^q from Nat.lt_two_pow_self.le)).trans
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change q + (d+B+1)*q ≤ width B d*q + _
    unfold width
    nlinarith [Nat.zero_le ((d+1)*Nat.sqrt (n*k)/4096)]
  · exact fun r => residue_rank K p ⟨a,rfl⟩ (bin_group K V hn h) r.val
  · intro z _ f
    let b : Fin q := ⟨W z.1 z.2 % q, Nat.mod_lt _ hq⟩
    rw [Finset.sum_eq_single b]
    · simp [b,W,q]
    · intro i _ hi
      have he : W z.1 z.2 % q ≠ i.val := fun he => hi (Fin.ext he.symm)
      simp [he]
    · simp

private lemma close_unique {t M q a b : ℕ} (_hm : 0 < M) (ha : 2*Nat.dist t (M*a) < M*q)
    (hb : 2*Nat.dist t (M*b) < M*q) (he : a % q = b % q) : a = b := by
  have hx := Nat.dist.triangle_inequality (M*a) t (M*b)
  rw [Nat.dist_comm (M*a) t, Nat.dist_mul_left] at hx
  have hd : Nat.dist a b < q := Nat.lt_of_mul_lt_mul_left (by omega : M*Nat.dist a b < M*q)
  rcases le_total a b with h|h
  · have hq := Nat.ModEq.dvd' (show Nat.ModEq q a b from he)
    rw [Nat.dist_eq_sub_of_le h] at hd
    by_contra hn
    exact (Nat.le_of_dvd (by omega) hq).not_gt hd
  · have hq := Nat.ModEq.dvd' (show Nat.ModEq q b a from he.symm)
    rw [Nat.dist_eq_sub_of_le_right h] at hd
    by_contra hn
    exact (Nat.le_of_dvd (by omega) hq).not_gt hd

private noncomputable def decode (n m q r w : ℕ) : ℕ :=
  if h : ∃ j, j % q = r ∧ 2*Nat.dist (n*w) (m*j) < m*q then h.choose else 0

private lemma decode_ok {j w n m q : ℕ} (hm : 0 < m)
    (ht : 2*Nat.dist (n*w) (m*j) < m*q) : decode n m q (j % q) w = j := by
  have h : ∃ b, b % q = j % q ∧ 2*Nat.dist (n*w) (m*b) < m*q := ⟨j,rfl,ht⟩
  rw [decode, dite_eq_left h]
  exact close_unique hm h.choose_spec.2 ht h.choose_spec.1

private lemma recombine (p a v w : ℕ) :
    (v + p * (w % p^a)) % p^(a+1) = (v + p*w) % p^(a+1) := by
  rw [pow_succ']
  exact ((Nat.mod_modEq w (p^a)).mul_left' p).add_left v

def Modular (K : Type) [Field K] (p B n : ℕ) (X Y : Type) [Fintype X] [Fintype Y] : Prop :=
  ∀ (d k : ℕ) (V : Fin n → X → Y → ℕ), 1 ≤ k → (∀ i, BinCost K d (V i)) →
    ∀ a, Joint K (M B d n k (p^a)) k (fun x y => (∑ i, V i x y) % p^a)

def Exact (K : Type) [Field K] (p B n : ℕ) (X Y : Type) [Fintype X] [Fintype Y] : Prop :=
  ∀ (d k : ℕ) (V : Fin n → X → Y → ℕ), 1 ≤ k → (∀ i, BinCost K d (V i)) →
    (∀ i x y, V i x y < p) → Joint K (E p B d n k) k (fun x y => ∑ i, V i x y)

theorem counting (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (X Y : Type) [Fintype X] [Fintype Y] (hb : 8 ≤ B) (hB : 4 * gap p B ^ 2 ≤ 2^B)
    (n : ℕ) : Modular K p B n X Y ∧ Exact K p B n X Y := by
  have hp := (Fact.out : p.Prime).two_le
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hmod : Modular K p B n X Y := by
      intro d k V hk hc a
      by_cases hn : n ≤ 2^B
      · exact direct p V hn hc a k
      cases a with
      | zero =>
        simp only [pow_zero, Nat.mod_one]
        exact flat K X Y _ _
      | succ a =>
        obtain ⟨hsmall, hfit, _⟩ := smaller_group hb (lt_of_not_ge hn)
        obtain ⟨A,U,hA,hU,hlt,he⟩ := carry_group K p V hfit hc
        obtain ⟨h₁,h₂⟩ := ih _ hsmall
        have h := (h₂ _ (k+1) A (by omega) hA hlt).map₂
          (h₁ _ (k+1) U (by omega) hU a) (fun v w => (v+p*w)%p^(a+1))
        have eq : (fun x y => ((∑ i, A i x y)+p*((∑ i, U i x y)%p^a))%p^(a+1)) =
            fun x y => (∑ i, V i x y)%p^(a+1) := by
          funext x y
          rw [recombine,he]
        rw [eq] at h
        exact h.weaken (grouped hp hk (lt_of_not_ge hn) hb hB d a) le_rfl
    refine ⟨hmod, ?_⟩
    intro d k V hk hc hv
    by_cases hn : n = 0
    · subst n
      simp only [Finset.univ_eq_empty,Finset.sum_empty]
      exact flat K X Y _ _
    by_cases hs : n < 256
    · obtain ⟨a,ha,ha'⟩ := prime_cover p (n*p) Fact.out
      have he : (fun x y => (∑ i, V i x y)%p^a) = (fun x y => ∑ i, V i x y) := by
        funext x y
        apply Nat.mod_eq_of_lt
        have hh : (∑ i, V i x y) ≤ n*p := by
          simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hv i x y).le)
        omega
      have h := hmod d k V hk hc a
      rw [he] at h
      exact h.weaken (small hp hs (by omega) hk ha' B d) le_rfl
    obtain ⟨a,ha,ha'⟩ := prime_cover p (2^14*p*Nat.sqrt (n*k)) Fact.out
    have hm : 0 < n/256 := by omega
    obtain ⟨σ,hσ⟩ := rank_sample V hv hm (by omega) (by omega) hk (Nat.le_of_succ_le ha)
    have h := (hmod d (k+2) V (by omega) hc a).map₂
      ((ih (n/256) (by omega)).2 d (k+2) (fun i => V (σ i)) (by omega)
        (fun i => hc _) (fun i => hv _)) (decode n (n/256) (p^a))
    apply Joint.weaken (d := M B d n (k+2) (p^a) + E p B d (n/256) (k+2)) (k := k) _
      (sampled hp hk ha' (by omega) B d) le_rfl
    exact h.correct (P := fun z => 2 * Nat.dist (n * ∑ i, V (σ i) z.1 z.2)
        (n/256 * ∑ i, V i z.1 z.2) < n/256*p^a)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (by omega : k+1 ≤ k+2))).trans hσ)
      (fun _ he => decode_ok hm he)

end Count
end PHCC

end PartJointCount


/-! ## CountingWindow -/
section PartCountingWindow

/-!
# Choosing the central counting window

Take m = Z² k and x = Z k, so the natural fluctuation scale √(m k) is
exactly x. The number of translates L depends only on p and the cost B.
-/
namespace PHCC

private theorem window_power (p D x : ℕ) [Fact p.Prime] (hd : 1 ≤ D)
    (hx : 128*p*D ≤ x) :
    ∃ a : ℕ, x < (128*p*D)*p^a ∧ 64*(D*p^a) ≤ x := by
  have hp := (Fact.out : p.Prime)
  let C := 128*p*D
  have hC : 0 < C := by unfold C; have := hp.pos; positivity
  obtain ⟨a,ha,hb⟩ := prime_cover p (x/C) hp
  refine ⟨a,(Nat.lt_mul_div_succ x hC).trans_le (Nat.mul_le_mul_left C ha),?_⟩
  have hmc : C*(x/C+1) ≤ 2*x := by
    rw [Nat.mul_add, Nat.mul_one]
    have hm := Nat.mul_div_le x C
    change C ≤ x at hx
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p by have := hp.pos; positivity)
  calc
    (2*p) * (64*(D*p^a)) = C * p^a := by unfold C; ring
    _ ≤ C * (p * (x/C+1)) := Nat.mul_le_mul_left _ hb
    _ = p * (C * (x/C+1)) := by ring
    _ ≤ p * (2*x) := Nat.mul_le_mul_left _ hmc
    _ = 2*p*x := by ring

private theorem window_size {L x q : ℕ} (hl : 16*L ≤ x) (hx : 16 ≤ x)
    (hq : 64*q ≤ x) : 2*q*L ≤ 2^(x/4) := by
  calc
    _ ≤ 2 * (2^q) * (2^L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le
    _ = 2^(1+q+L) := by rw [pow_add, pow_add, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The window covers the likely overlaps while leaving room for all
pads. The final two terms bound the costs of masking and summing. -/
theorem counting_window (p B : ℕ) [Fact p.Prime] :
    ∃ L Z₀ : ℕ, 1 ≤ L ∧ 64 ≤ Z₀ ∧ ∀ (k Z : ℕ), 1 ≤ k → Z₀ ≤ Z →
      let m := Z^2*k
      ∃ a u T : ℕ,
        let q := p^a
        let h := (2*B+4)*q + Nat.sqrt (m*(64*k))/4096
        1 ≤ T ∧ 4*T ≤ m ∧ 64*m*(64*k+1) ≤ T^2 ∧ u+q*L ≤ m/2+1 ∧
        (∀ w : ℕ, Nat.dist (4*w) m ≤ 4*T → u ≤ w ∧ w < u+q*L) ∧
        8*h ≤ Z*k ∧ q ≤ Z*k ∧ 2*q*L ≤ 2^(Z*k/4) := by
  let D := 2*B+4
  let C := 128*p*D
  let L := 500*C
  have hd : 1 ≤ D := by unfold D; omega
  have hc : 1 ≤ C := by
    have hp := (Fact.out : p.Prime).pos
    unfold C
    exact Nat.succ_le_of_lt (by positivity)
  have hl : 1 ≤ L := by unfold L; omega
  refine ⟨L,16*L+20000,hl,by omega,?_⟩
  intro k Z hk hz
  let m := Z^2*k
  let x := Z*k
  have hx : Z ≤ x := Nat.le_mul_of_pos_right _ hk
  have hxC : C ≤ x := by unfold L at hz; omega
  obtain ⟨a,ha,hb⟩ := window_power p D x hd hxC
  let q := p^a
  change x < C*q at ha
  change 64*(D*q) ≤ x at hb
  have hq : 64*q ≤ x := by have := Nat.le_mul_of_pos_left q hd; omega
  have hbig : (16*L+20000)*x ≤ m := by
    unfold m x
    rw [pow_two,mul_assoc Z]
    exact Nat.mul_le_mul_right _ hz
  have hwide : 500*x ≤ q*L := by
    unfold L
    rw [show q*(500*C) = 500*(C*q) by ring]
    exact Nat.mul_le_mul_left _ ha.le
  have hnarrow : 16*(q*L) ≤ m := by
    calc
      _ = 16*L*q := by ring
      _ ≤ (16*L+20000)*x := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ m := hbig
  have hmass : 20000*x ≤ m :=
    (Nat.mul_le_mul_right x (show 20000 ≤ 16*L+20000 by omega)).trans hbig
  have hsqrt : Nat.sqrt (m*(64*k)) = 8*x := by
    rw [show m*(64*k) = (8*x)^2 by unfold m x; ring, Nat.sqrt_eq']
  refine ⟨a, m/4-100*x, 100*x, ?_⟩
  change 1 ≤ 100*x ∧ 4*(100*x) ≤ m ∧ 64*m*(64*k+1) ≤ (100*x)^2 ∧
    m/4-100*x+q*L ≤ m/2+1 ∧
    (∀ w : ℕ, Nat.dist (4*w) m ≤ 4*(100*x) → m/4-100*x ≤ w ∧ w < m/4-100*x+q*L) ∧
    8*(D*q + Nat.sqrt (m*(64*k))/4096) ≤ x ∧ q ≤ x ∧ 2*q*L ≤ 2^(x/4)
  rw [hsqrt]
  refine ⟨by omega,by omega,?_,by omega,?_,by omega,by omega,
    window_size (by omega) (by omega) hq⟩
  · have hmk : m*k = x^2 := by unfold m x; ring
    have hm := Nat.le_mul_of_pos_right m hk
    nlinarith only [hmk, hm, Nat.zero_le m]
  · intro w h
    unfold Nat.dist at h
    omega

end PHCC

end PartCountingWindow


/-! ## RankBoost -/
section PartRankBoost

/-!
# Amplification by a fixed multiple of the error exponent

For k large we use the existing pointwise accuracy: the scaled error 3ε
is squared by one ternary majority. For bounded k the constant-error
amplifier suffices. Neither case incurs a factor depending on k in log rank.
-/

namespace PHCC
open Finset

/-- Uniform finite-seed probabilistic rank at pointwise error
min(1/3, 2^(-k)), with the rank bounded for every seed. -/
def PRankAt {X Y : Type} [Fintype X] [Fintype Y] (p : ℕ) [Fact p.Prime]
    (r k : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
    (∀ w, (P w).rank ≤ 2^r) ∧ ∀ x y,
      max 3 (2^k) * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω

/-- The rank overhead depends only on the multiplier of the error exponent. -/
def rankBoostCost (D : ℕ) : ℕ := 108*(3*D+1)^2

namespace PRankAt
variable {p r k : ℕ} [Fact p.Prime] {X Y : Type} [Fintype X] [Fintype Y]
  {f : X → Y → Bool}

/-- In each round, triple the rank budget (with three bits of slack)
and double the accuracy exponent of the scaled error. -/
private theorem iter (h : PRankAt p r k f) (hk : 2 ≤ k) (t : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
      (∀ w, (P w).rank ≤ 2^(3^t*(r+3)-3)) ∧ ∀ x y,
        3 * 2^(2^t*(k-2)) * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1)
          ≤ Fintype.card Ω := by
  induction t with
  | zero =>
    obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
    refine ⟨Ω,hΩ,hne,P,?_,?_⟩
    · simpa using hP
    intro x y
    rw [pow_zero,one_mul]
    refine (Nat.mul_le_mul_right _ ?_).trans (he x y)
    apply le_trans _ (le_max_right _ _)
    calc
      3 * 2^(k-2) ≤ 2^2 * 2^(k-2) := Nat.mul_le_mul_right _ (by decide)
      _ = 2^k := by rw [← pow_add, Nat.add_sub_of_le hk]
  | succ t ih =>
    obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := ih
    let Q (w : Ω × Ω × Ω) : Matrix X Y (ZMod p) :=
      Matrix.of fun x y => maj3 (P w.1 x y) (P w.2.1 x y) (P w.2.2 x y)
    refine ⟨_,inferInstance,inferInstance,Q,?_,?_⟩
    · intro w
      refine (rank_maj3 _ _ _ _ (Nat.one_le_pow _ _ (by decide))
        (hP w.1) (hP w.2.1) (hP w.2.2)).trans ?_
      have ht : 3 ≤ 3^t*(r+3) :=
        le_trans (by omega : 3 ≤ r+3) (Nat.le_mul_of_pos_left _ (by positivity))
      rw [← Nat.pow_mul, show 4 = (2:ℕ)^2 by decide, ← Nat.pow_add, pow_succ' 3, mul_assoc 3 (3^t)]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro x y
      rw [pow_succ' 2, two_mul, add_mul]
      exact double_accuracy (fun w (_ : Unit) => P w x y) (fun _ => f x y)
        () _ (he x y)

private theorem fix_list {a b : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (K : Type) [Field K] [DecidableEq K] [CharP K p]
    (P : Ω → Matrix X Y (ZMod p)) (hP : ∀ w, (P w).rank ≤ 2^b)
    (he : ∀ x y, 2^a * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω) : ListApprox K f a b := by
  intro I _ u v
  let err (w : Ω) (i : I) := if P w (u i) (v i) = ((f (u i) (v i)).toNat : ZMod p)
    then 0 else (1:ℕ)
  have h : (∑ w, 2^a * ∑ i, err w i) ≤ ∑ _ : Ω, Fintype.card I := by
    rw [← mul_sum, sum_comm, mul_sum]
    have hh := sum_le_sum (s := univ) (fun i _ => he (u i) (v i))
    simpa only [err,sum_const,card_univ,smul_eq_mul,mul_comm] using hh
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty h
  let φ := ZMod.castHom (show p ∣ p from dvd_refl _) K
  refine ⟨_,(rk_field_map φ (P w)).trans (hP w),?_⟩
  refine (Nat.mul_le_mul_left _ (sum_le_sum ?_)).trans hw
  intro i _
  by_cases hi : P w (u i) (v i) = ((f (u i) (v i)).toNat : ZMod p)
  · simp [err,hi]
  · simp only [err,hi,ite_false]
    split <;> omega

/-- Amplify the error exponent by an arbitrary factor D, then fix a seed
for any finite list of entries and extend scalars to the target field. -/
theorem toListApprox (h : PRankAt p r k f) (K : Type) [Field K] [DecidableEq K]
    [CharP K p] (D : ℕ) : ListApprox K f (D*k) (rankBoostCost D * (r+3)) := by
  by_cases hk : k ≤ 3
  · obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
    intro u v
    obtain ⟨A,hA,ha⟩ := rank_sim K p (f:=f) P hP (fun x y =>
      (Nat.mul_le_mul_right _ (le_max_left _ _)).trans (he x y)) (D*k) u v
    refine ⟨A,hA.trans (Nat.pow_le_pow_right (by decide) ?_),ha⟩
    unfold rankBoostCost
    have hdk : D*k ≤ 3*D := by rw [mul_comm D]; exact Nat.mul_le_mul_right _ hk
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  let t := (Nat.log 2 (3*D+1)).succ
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h.iter (by omega) t
  have ht : 3*D+1 < 2^t := Nat.lt_pow_succ_log_self (by decide) _
  have ha : D*k ≤ 2^t*(k-2) := by
    calc
      D*k ≤ D*(2*(k-2)) := Nat.mul_le_mul_left D (by omega)
      _ = (2*D)*(k-2) := by ring
      _ ≤ 2^t*(k-2) := Nat.mul_le_mul_right _ (by omega)
  have hb : 3^t ≤ rankBoostCost D := by
    have ht' : 2^t ≤ 2*(3*D+1) := by
      unfold t
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
    refine (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) t).trans ?_
    rw [← pow_mul, mul_comm 2 t, pow_mul]
    refine (Nat.pow_le_pow_left ht' _).trans ?_
    unfold rankBoostCost
    nlinarith
  refine fix_list K P (fun w => (hP w).trans (Nat.pow_le_pow_right (by decide) ?_)) ?_
  · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hb)
  · intro x y
    refine (Nat.mul_le_mul_right _ ?_).trans (he x y)
    exact (Nat.pow_le_pow_right (by decide) ha).trans (Nat.le_mul_of_pos_left _ (by decide))

/-- One common orientation works for every legal padding and every
choice of input list. The rank cost is independent of the padding. -/
theorem padded {m n s : ℕ} {g : X → Y → Bool} {F : ℕ → Bool}
    (h : PRankAt p r k (Lift g F n))
    (K : Type) [Field K] [DecidableEq K] [CharP K p]
    (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hm : 2*m ≤ n) (D : ℕ) :
    ∃ e : Bool, ∀ j, m ≤ j → j ≤ n-2*m →
      ListApprox K (fun x y : Bits m => orient F n e (j+s*bitOverlap x y))
        (D*k) (rankBoostCost D * (r+3)) := by
  obtain ⟨t,e,ht,he,hpad⟩ := gadget_padded_reduction g hg
  have hts : t = s := by have := he.trans hx.symm; omega
  subst t
  refine ⟨e,?_⟩
  intro j hj hj' I _ u v
  obtain ⟨A,B,hab⟩ := hpad m n j hj (by omega)
  obtain ⟨M,hM,herr⟩ := h.toListApprox K D (fun i => A (u i)) (fun i => B (v i))
  refine ⟨M.submatrix A B,(M.rank_submatrix_le A B).trans hM,?_⟩
  have hval (x y : Bits m) :
      orient F n e (j+s*bitOverlap x y) = Lift g F n (A x) (B y) := by
    rw [← hab x y,lift_flipped]
  simpa only [Matrix.submatrix_apply,hval] using herr

end PRankAt

end PHCC

end PartRankBoost


/-! ## SharpRigid -/
section PartSharpRigid

/-!
# The rigidity scale for variable accuracy

Use a window of length m = Z² k. With H = k the square root in the price
bound is exactly Zk, so the rank threshold and error exponents are integers.
-/

namespace PHCC

/-- The error allowance includes a union bound over three error sources. -/
theorem sharp_rigid {K : Type} [Field K] {m Z k : ℕ}
    (hm : m = Z^2*k) (hZ : 64 ≤ Z) (hk : 1 ≤ k)
    {c : K} {P} (hp : PriceRules (m:ℝ) (kernelMat m c) P)
    (A : Matrix (Bits m) (Bits m) K)
    (he : 2^(64*k) * supportCount (kernelMat m c - A) ≤ 3*2^(2*m)) :
    2^(Z*k) < A.rank := by
  have hs : 64*k ≤ m := by
    rw [hm]
    exact Nat.mul_le_mul_right _ (hZ.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have hs' : 32*k ≤ 2*m := by omega
  have he' : supportCount (kernelMat m c - A) ≤ 2^(2*m-32*k) := by
    apply Nat.le_of_mul_le_mul_left (c := 2^(64*k)) _ (by positivity)
    refine he.trans ?_
    calc
      _ ≤ 2^(32*k) * 2^(2*m) :=
        Nat.mul_le_mul_right _ ((by decide : 3 ≤ 2^2).trans
          (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = _ := by
        rw [← pow_add, ← pow_add, show 32*k+2*m = 64*k+(2*m-32*k) by omega]
  have hrange : (k:ℝ) ≤ (m:ℝ)/64 := by
    have h64 : (64:ℝ)*k ≤ m := by exact_mod_cast hs
    linarith
  have hcast : 2*(m:ℝ) - 32*(k:ℝ) = ((2*m-32*k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs']
    push_cast
    rfl
  have hsq : (m:ℝ)*k = ((↑(Z*k) : ℝ))^2 := by
    rw [hm]
    push_cast
    ring
  have h := price_rigidity hp (H := (k:ℝ)) (by exact_mod_cast hk) hrange A
  rw [hcast, Real.rpow_natCast, hsq, Real.sqrt_sq (by positivity), Real.rpow_natCast] at h
  have hrank := h (by exact_mod_cast he')
  exact_mod_cast hrank

/-- Rounding up in units of k adds at most k to the exponent.
The constant C depends only on the minimum scale and amplification cost. -/
theorem choose_scale (Z₀ L : ℕ) : ∃ C : ℕ, ∀ r k : ℕ, 1 ≤ k → ∃ Z : ℕ,
    Z₀ ≤ Z ∧ 8*(rankBoostCost (64+L)*(r+3)) ≤ Z*k ∧ Z*k ≤ C*(r+k) := by
  let D := rankBoostCost (64+L)
  refine ⟨Z₀+1+24*D, ?_⟩
  intro r k hk
  let A := 8*(D*(r+3))
  refine ⟨Z₀ + (A/k + 1), Nat.le_add_right _ _, ?_, ?_⟩
  · have h := Nat.lt_mul_div_succ A hk
    rw [Nat.mul_comm] at h
    exact h.le.trans (Nat.mul_le_mul_right _ (by omega))
  · calc
      _ = (Z₀+1)*k + (A/k)*k := by ring
      _ ≤ (Z₀+1)*(r+k) + A :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.div_mul_le_self _ _)
      _ ≤ (Z₀+1)*(r+k) + 24*D*(r+k) := by
        apply Nat.add_le_add_left
        calc
          A = (8*D)*(r+3) := by unfold A; ring
          _ ≤ (8*D)*(3*(r+k)) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      _ = _ := by rw [Nat.add_mul (Z₀+1) (24*D)]

end PHCC

end PartSharpRigid


/-! ## ShiftDecode -/
section PartShiftDecode

/-!
# Decoding short translated windows one residue at a time

Choose a separate list of input pairs for each residue. Approximating a
window on its own list charges errors only for the shifts in that window.
The masks are tested simultaneously. Their rank cost is paid in every
summand but their error cost is paid just once.
-/

namespace PHCC

open Finset
variable {K : Type} [Field K] [DecidableEq K]
variable {m n q L J s R k h t a u : ℕ} {F : ℕ → Bool}

namespace ShiftDecode

/-- The smallest integer at least u in a given residue class. -/
private def first (u q r : ℕ) : ℕ := u + (r + q - u % q) % q

private theorem first_lt (hq : 0 < q) (u r : ℕ) : first u q r < u + q :=
  Nat.add_lt_add_left (Nat.mod_lt _ hq) _

private theorem decompose (hq : 0 < q) {w r : ℕ} (hr : w % q = r)
    (hl : u ≤ w) (hu : w < u + q*L) :
    ∃ z : Fin L, w = first u q r + q*z.val := by
  subst r
  have hm : w % q + q ≡ w [MOD q] := by simp [Nat.ModEq]
  have huq := Nat.mod_lt u hq
  have he : (w % q + q - u % q) % q = (w-u) % q :=
    Nat.ModEq.sub (by omega) hl hm (Nat.mod_modEq u q)
  have ht : (w-u)/q < L := (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm]; omega)
  refine ⟨⟨_,ht⟩, ?_⟩
  simp only [first, he, Nat.add_assoc, Nat.mod_add_div]
  omega

/-- Add the errors within a single restricted list. -/
private theorem on_list {I : Type} [Fintype I] (x y : I → Bits m)
    (P : I → Prop) [DecidablePred P]
    (f : Fin J → Bits m → Bits m → Bool) (c : Fin J → K)
    (T : Matrix (Bits m) (Bits m) K)
    (hval : ∀ z, P z → ∑ i, c i * ((f i (x z) (y z)).toNat : K) = T (x z) (y z))
    (hf : ∀ i, ListApprox K (f i) t R)
    (hL : 0 < L) (hJ : J ≤ L) (ht : 2^k * L ≤ 2^t) :
    ∃ B : Matrix (Bits m) (Bits m) K, B.rank ≤ L * 2^R ∧
      2^k * (∑ z, if P z ∧ B (x z) (y z) ≠ T (x z) (y z) then 1 else 0) ≤
        Fintype.card I := by
  choose A hA using fun i => hf i x y
  let B := ∑ i, c i • A i
  let E := fun (i : Fin J) (z : I) =>
    if A i (x z) (y z) = ((f i (x z) (y z)).toNat : K) then 0 else (1 : ℕ)
  refine ⟨B, (rank_sum_smul A c (2^R) (fun i => (hA i).1)).trans
    (Nat.mul_le_mul_right _ (by simpa using hJ)), ?_⟩
  have hz (z : I) : (if P z ∧ B (x z) (y z) ≠ T (x z) (y z) then 1 else 0)
      ≤ ∑ i, E i z := by
    split
    · rename_i hw
      by_cases he : ∀ i, A i (x z) (y z) = ((f i (x z) (y z)).toNat : K)
      · exfalso
        apply hw.2
        simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, he]
        exact hval z hw.1
      · push Not at he
        obtain ⟨i,hi⟩ := he
        have hi' : E i z = 1 := ite_eq_right hi
        exact hi'.ge.trans (single_le_sum (fun j _ => Nat.zero_le (E j z)) (mem_univ i))
    · exact Nat.zero_le _
  refine (Nat.mul_le_mul_left _ (sum_le_sum fun z _ => hz z)).trans ?_
  apply Nat.le_of_mul_le_mul_left (c := L) _ hL
  rw [← Nat.mul_assoc, Nat.mul_comm L (2^k), sum_comm]
  refine (Nat.mul_le_mul_right _ ht).trans ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum (fun i _ => (hA i).2)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hJ

/-- Averaging over the disjoint residue classes loses no factor q. -/
private theorem union_fibers {I : Type} [Fintype I] (ρ : I → Fin q)
    (E : Fin q → I → ℕ)
    (hE : ∀ r, 2^k * (∑ z : {z // ρ z = r}, E r z.val) ≤
      Fintype.card {z // ρ z = r}) :
    2^k * (∑ z, E (ρ z) z) ≤ Fintype.card I := by
  have hc := Fintype.sum_fiberwise ρ (fun _ => (1 : ℕ))
  simp only [sum_const, card_univ, smul_eq_mul, Nat.mul_one] at hc
  rw [← Fintype.sum_fiberwise ρ (fun z => E (ρ z) z), Finset.mul_sum, ← hc]
  refine sum_le_sum fun r _ => ?_
  have he (z : {z // ρ z = r}) : E (ρ z.val) z.val = E r z.val := by rw [z.property]
  simp_rw [he]
  exact hE r

private abbrev Pair (m : ℕ) := Bits m × Bits m

private def residue (hq : 0 < q) (z : Pair m) : Fin q :=
  ⟨bitOverlap z.1 z.2 % q, Nat.mod_lt _ hq⟩

private def inRange (u q L : ℕ) (z : Pair m) : Prop :=
  u ≤ bitOverlap z.1 z.2 ∧ bitOverlap z.1 z.2 < u+q*L

private instance (z : Pair m) : Decidable (inRange u q L z) := by
  unfold inRange
  infer_instance

/-- Combine one receiver for each residue using approximate masks. The error
bound includes the mask error, the interval tail, and the active receiver. -/
private theorem combine (hq : 0 < q) (T : Matrix (Bits m) (Bits m) K)
    (M : ℕ → Matrix (Bits m) (Bits m) K)
    (hm : ∀ r, r < q → (M r).rank ≤ 2^h)
    (he : 2^k * (∑ z : Pair m, if (∀ r : Fin q,
      M r.val z.1 z.2 = if bitOverlap z.1 z.2 % q = r.val then 1 else 0)
        then 0 else 1) ≤ Fintype.card (Pair m))
    (hi : 2^k * (∑ z : Pair m, if inRange u q L z then 0 else 1) ≤ Fintype.card (Pair m))
    (B : Fin q → Matrix (Bits m) (Bits m) K)
    (hr : ∀ r, (B r).rank ≤ L*2^R)
    (hb : ∀ r, 2^k * (∑ z : {z : Pair m // residue hq z = r},
      if inRange u q L z.val ∧ B r z.val.1 z.val.2 ≠ T z.val.1 z.val.2 then 1 else 0)
        ≤ Fintype.card {z : Pair m // residue hq z = r}) :
    ∃ A : Matrix (Bits m) (Bits m) K, A.rank ≤ q*L*2^(R+h) ∧
      2^k * supportCount (T-A) ≤ 3*2^(2*m) := by
  let V := fun r : Fin q => Matrix.of fun x y => M r.val x y * B r x y
  let A := ∑ r, V r
  have hV (r : Fin q) : (V r).rank ≤ L*2^(R+h) := by
    refine (rk_pointwise_mul (M r.val) (B r)).trans ?_
    refine (Nat.mul_le_mul (hm _ r.isLt) (hr r)).trans ?_
    rw [pow_add]; exact (by ring : 2^h*(L*2^R) = L*(2^R*2^h)).le
  refine ⟨A, ?_, ?_⟩
  · have hA := rank_sum_smul V (fun _ => (1 : K)) _ hV
    simpa only [A, one_smul, Fintype.card_fin, Nat.mul_assoc] using hA
  let good := fun z : Pair m => ∀ r : Fin q,
    M r.val z.1 z.2 = if bitOverlap z.1 z.2 % q = r.val then 1 else 0
  let _ : DecidablePred good := fun z => by unfold good; infer_instance
  have read (z : Pair m) (hg : good z) : A z.1 z.2 = B (residue hq z) z.1 z.2 := by
    unfold A
    rw [Matrix.sum_apply, Fintype.sum_eq_single (residue hq z)]
    · change M (residue hq z).val z.1 z.2 * _ = _
      rw [hg (residue hq z), ite_eq_left (by rfl), one_mul]
    · intro r hne
      have hn : bitOverlap z.1 z.2 % q ≠ r.val := fun h => hne (Fin.ext h.symm)
      simp only [V, Matrix.of_apply, hg r, ite_eq_right hn, zero_mul]
  let E := fun (r : Fin q) (z : Pair m) =>
    if inRange u q L z ∧ B r z.1 z.2 ≠ T z.1 z.2 then 1 else (0 : ℕ)
  have total := union_fibers (residue hq) E hb
  have bound : supportCount (T-A) ≤ ∑ z : Pair m,
      ((if good z then 0 else 1) + (if inRange u q L z then 0 else 1) +
        E (residue hq z) z) := by
    unfold supportCount
    rw [card_filter]
    refine sum_le_sum fun z _ => ?_
    split
    · rename_i hbad
      by_cases hg : good z
      · by_cases hin : inRange u q L z
        · have hn : B (residue hq z) z.1 z.2 ≠ T z.1 z.2 := by
            intro h
            apply hbad
            rw [Matrix.sub_apply, read z hg, h, sub_self]
          simp [E, hg, hin, hn]
        · rw [ite_eq_right hin]; omega
      · rw [ite_eq_right hg]; omega
    · exact Nat.zero_le _
  refine (Nat.mul_le_mul_left _ bound).trans ?_
  rw [sum_add_distrib, sum_add_distrib, Nat.mul_add, Nat.mul_add]
  refine (Nat.add_le_add (Nat.add_le_add he hi) total).trans ?_
  have hcard : Fintype.card (Pair m) = 2^(2*m) := by simp [Pair, Bits, two_mul, pow_add]
  rw [hcard]; omega

/-- Subtract the first representative from each start in the window. On
this residue class the remaining displacement is an integral step count. -/
private theorem one_residue (hs : s=1 ∨ s=2) (hq : 0 < q) (hL : 0 < L)
    (hu : u+q*L ≤ m/2+1) (ht : 2^k*L ≤ 2^t)
    (hlist : ∀ j, m ≤ j → j ≤ n-2*m →
      ListApprox K (fun x y : Bits m => F (j+s*bitOverlap x y)) t R)
    (z : K) (j : Fin J → ℕ) (b : Fin J → K) (hJ : J ≤ L)
    (hj : ∀ i, 2*m ≤ j i ∧ j i ≤ n-2*m)
    (hwin : ∀ v : Fin L,
      ∑ i, b i * ((F (j i + s*q*v.val)).toNat : K) = (z^q)^v.val)
    (r : Fin q) :
    ∃ B : Matrix (Bits m) (Bits m) K, B.rank ≤ L*2^R ∧
      2^k * (∑ w : {w : Pair m // residue hq w = r},
        if inRange u q L w.val ∧ B w.val.1 w.val.2 ≠ kernelMat m z w.val.1 w.val.2
          then 1 else 0) ≤ Fintype.card {w : Pair m // residue hq w = r} := by
  let α := first u q r.val
  have hα : s*α ≤ m := by
    have ha : α < u + q := first_lt hq _ _
    have hqL := Nat.le_mul_of_pos_right q hL
    rcases hs with rfl|rfl <;> omega
  let f := fun i (x y : Bits m) => F (j i - s*α + s*bitOverlap x y)
  have hf (i : Fin J) : ListApprox K (f i) t R :=
    hlist (j i - s*α) (by have := (hj i).1; omega) (by have := (hj i).2; omega)
  apply on_list (fun w : {w : Pair m // residue hq w = r} => w.val.1)
    (fun w => w.val.2) (fun w => inRange u q L w.val) f
    (fun i => z^α*b i) (kernelMat m z) _ hf hL hJ ht
  intro w hw
  have hres : bitOverlap w.val.1 w.val.2 % q = r.val :=
    congrArg Fin.val w.property
  obtain ⟨v,hv⟩ := decompose hq hres hw.1 hw.2
  change bitOverlap w.val.1 w.val.2 = α + q*v.val at hv
  have hval (i : Fin J) : f i w.val.1 w.val.2 = F (j i + s*q*v.val) := by
    unfold f
    rw [hv, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.sub_add_cancel
      (show s*α ≤ j i by have := (hj i).1; omega)]
  calc
    _ = z^α * ∑ i, b i * ((F (j i + s*q*v.val)).toNat : K) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hval, mul_assoc]
    _ = kernelMat m z w.val.1 w.val.2 := by
      rw [hwin, kernelMat, Matrix.of_apply, hv, pow_add, pow_mul]

end ShiftDecode

/-- Recover an exponential kernel from short windows and approximate
residue masks, unless the profile is already periodic on its center.
The loss in error is a factor of three, independent of q. -/
theorem shift_decode [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hs : s=1 ∨ s=2) (hm0 : 0 < m) (hq : 0 < q) (hL : 0 < L)
    (ha : L ≤ p^a) (hu : u+q*L ≤ m/2+1) (ht : 2^k*L ≤ 2^t)
    (hlist : ∀ j, m ≤ j → j ≤ n-2*m →
      ListApprox K (fun x y : Bits m => F (j+s*bitOverlap x y)) t R)
    (M : ℕ → Matrix (Bits m) (Bits m) K) (hm : ∀ r, r<q → (M r).rank ≤ 2^h)
    (he : 2^k * (∑ z : Bits m × Bits m, if (∀ r : Fin q,
      M r.val z.1 z.2 = if bitOverlap z.1 z.2 % q = r.val then 1 else 0)
        then 0 else 1) ≤ Fintype.card (Bits m × Bits m))
    (hi : 2^k * (∑ z : Bits m × Bits m,
      if u ≤ bitOverlap z.1 z.2 ∧ bitOverlap z.1 z.2 < u+q*L
        then 0 else 1) ≤ Fintype.card (Bits m × Bits m)) :
    Central F n (5*m) (s*q*p^a) ∨
      ∃ (c : K) (A : Matrix (Bits m) (Bits m) K), c ≠ 0 ∧ c ≠ 1 ∧
        A.rank ≤ q*L*2^(R+h) ∧ 2^k*supportCount (kernelMat m c - A) ≤ 3*2^(2*m) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rcases window_alternative (fun j => ((F j).toNat : K)) L (s*q) (2*m) (n-2*m) p a ha
    with ⟨c,J,j,b,hc,hc',hJ,hj,hwin⟩ | hper
  · right
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq c hq
    have hz0 : z ≠ 0 := fun he => hc (by rw [← hz, he, zero_pow hq.ne'])
    have hz1 : z ≠ 1 := fun he => hc' (by rw [← hz, he, one_pow])
    rw [← hz] at hwin
    choose B hB using ShiftDecode.one_residue hs hq hL hu ht hlist z j b hJ hj hwin
    obtain ⟨A,hr,he'⟩ := ShiftDecode.combine (L := L+1) (R := R) (u := u)
      hq (kernelMat m z) M hm he hi B (fun r => (hB r).1) (fun r => (hB r).2)
    exact ⟨z,A,hz0,hz1,hr,he'⟩
  · left
    have hlen : s*q*(L+1) ≤ 3*m := by
      change u+q*(L+1) ≤ m/2+1 at hu
      rw [Nat.mul_assoc]
      rcases hs with rfl|rfl <;> omega
    intro j hj hj'
    have he' := hper j (by omega) (by omega)
    cases h1 : F j <;> cases h2 : F (j + s*q*p^a) <;>
      simp_all only [Bool.toNat_false, Bool.toNat_true, Nat.cast_one, Nat.cast_zero,
        zero_ne_one, one_ne_zero]

end PHCC

end PartShiftDecode


/-! ## QuantPeriod -/
section PartQuantPeriod

/-! Quantitative extraction of a central period. The same scale controls
the rank threshold, window length and cost of later correcting the tails. -/

namespace PHCC

private theorem digit_cost (K : Type) [Field K] {m : ℕ} (i : Fin m) :
    BinCost K 0 (fun x y : Bits m => (x i && y i).toNat) := by
  intro j
  rw [zero_mul,pow_zero]
  cases j with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one]
    exact rk_ones
  | succ j =>
    cases j with
    | zero =>
      have he : ∀ a b : Bool, (((a && b).toNat.choose 1 : ℕ) : K) =
          (a.toNat:K) * b.toNat := by
        intro a b
        cases a <;> cases b <;> simp
      simp only [he]
      exact rk_rect (fun x : Bits m => ((x i).toNat:K)) (fun y : Bits m => ((y i).toNat:K))
    | succ j =>
      have he : ∀ b : Bool, b.toNat.choose (j+2) = 0 := by
        intro b
        apply Nat.choose_eq_zero_of_lt
        cases b <;> simp
      simp only [he, Nat.cast_zero]
      simpa using (rk_rect (fun _ : Bits m => (0:K)) (fun _ : Bits m => (0:K)))

/-- One approximation works for every residue. -/
theorem modular_overlap (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {B : ℕ} (hb : 8 ≤ B) (hB : 4 * Count.gap p B ^ 2 ≤ 2^B)
    (m k a : ℕ) (hk : 1 ≤ k) :
    Joint K ((2*B+4)*p^a + Nat.sqrt (m*k)/4096) k
      (fun x y : Bits m => bitOverlap x y % p^a) := by
  have h := (Count.counting K p (Bits m) (Bits m) hb hB m).1 0 k _
    hk (digit_cost K) a
  simpa only [bitOverlap, Count.M, Count.width, zero_add,one_mul] using h

private theorem interval_good {m k T u w : ℕ}
    (ht : 1 ≤ T) (htm : 4*T ≤ m) (htk : 64*m*(k+1) ≤ T^2)
    (hi : ∀ v : ℕ, Nat.dist (4*v) m ≤ 4*T → u ≤ v ∧ v < w) :
    2^k * (∑ z : Bits m × Bits m,
      if u ≤ bitOverlap z.1 z.2 ∧ bitOverlap z.1 z.2 < w then 0 else 1) ≤
      Fintype.card (Bits m × Bits m) := by
  refine le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_))
    (overlap_tail htm htk ht)
  intro z _
  by_cases h : Nat.dist (4 * bitOverlap z.1 z.2) m ≤ 4*T
  · exact (ite_eq_left (hi _ h)).le.trans (Nat.zero_le _)
  · rw [ite_eq_right h]
    split <;> omega

private theorem scale_rank {q L R h z : ℕ} (h₁ : 2*q*L ≤ 2^(z/4))
    (h₂ : 8*h ≤ z) (h₃ : 8*R ≤ z) : q*L*2^(R+h) ≤ 2^z := by
  have ha : q*L ≤ 2*q*L := Nat.mul_le_mul_right _ (by omega)
  apply (Nat.mul_le_mul_right _ (ha.trans h₁)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem scale_err {k L : ℕ} (hk : 1 ≤ k) :
    2^(64*k)*L ≤ (2:ℕ)^((64+L)*k) := by
  rw [add_mul, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hk)))

/-- For each sufficiently large integer scale Z, a log-rank budget
proportional to Zk forces period s times a power of p of order at most Zk
away from the outer 5 Z²k layers at each end. -/
theorem quantitative_period (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C Z₀ L : ℕ, 64 ≤ Z₀ ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {g : X → Y → Bool} {F : ℕ → Bool} {n s r k Z : ℕ},
      DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      1 ≤ k → Z₀ ≤ Z → 8*(rankBoostCost (64+L)*(r+3)) ≤ Z*k →
      PRankAt p r k (Lift g F n) →
      ∃ a, p^a ≤ C*(Z*k) ∧ Central F n (5*(Z^2*k)) (s*p^a) := by
  classical
  obtain ⟨K,hK,hAlg,hChar,hPrice⟩ := geo
  obtain ⟨B,hb,hB⟩ := Count.bigBlock p
  obtain ⟨L,Z₀,hL,hZ₀,hw⟩ := counting_window p B
  obtain ⟨b,hb',_⟩ := prime_cover p L Fact.out
  refine ⟨p^b,Z₀,L,hZ₀,?_⟩
  intro X Y _ _ g F n s r k Z hg hs hx hk hz hr h
  let m := Z^2*k
  have hZ := hZ₀.trans hz
  have hm : 64 ≤ m := hZ.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) Z).trans
    (Nat.le_mul_of_pos_right _ hk))
  obtain ⟨a,u,T,ht,htm,htk,hu,hi,hh,hq,hqL⟩ := hw k Z hk hz
  refine ⟨a+b,by rw [pow_add,mul_comm]; exact Nat.mul_le_mul_left _ hq, ?_⟩
  by_cases hn : 2*m ≤ n
  · obtain ⟨e,hlist⟩ := h.padded K hg hs hx hn (64+L)
    have hmask := modular_overlap K p hb hB m (64*k) a (by omega)
    obtain ⟨M,hM,he⟩ := hmask.masks (p^a)
    have hqp : 0 < p^a := pow_pos (Fact.out : p.Prime).pos _
    rcases shift_decode (p := p) hs (by omega : 0 < m) hqp hL
        (Nat.le_of_succ_le hb') hu (scale_err hk) hlist M hM he
        (interval_good ht htm htk hi) with hc | ⟨c,A,hc0,hc1,hA,he'⟩
    · rw [pow_add,← mul_assoc s]
      exact undo_orient hc
    · obtain ⟨P,hP⟩ := hPrice m hm c hc0 hc1
      exact ((sharp_rigid rfl hZ hk hP A he').not_ge
        (hA.trans (scale_rank hqL hh hr))).elim
  · change Central F n (5*m) _
    intro j hj hj'
    omega

end PHCC

end PartQuantPeriod


/-! ## TailArithmetic -/
section PartTailArithmetic

/-!
# Degree budget for truncated counting

The recursion samples about 1/64 of the positions, retains counts below
t/16, and asks for one more bit of accuracy. The recursive call consumes
at most half of the degree budget when t exceeds the base-case cutoff.
-/

namespace PHCC

theorem tail_radius {t k : ℕ} (hk : 1 ≤ k) (ht : 4194304*k < t) :
    1024*(Nat.sqrt (t*k)+k) ≤ t := by
  have hs : 2048 * Nat.sqrt (t*k) ≤ t := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    nlinarith only [Nat.sqrt_le (t*k), Nat.mul_le_mul_left t ht.le]
  omega

theorem tail_shrink {t k : ℕ} (hk : 1 ≤ k) (ht : 4194304*k < t) :
    2*(Nat.sqrt (t/16*(k+1))+(k+1)) ≤ Nat.sqrt (t*k)+k := by
  have hs : 2048*k ≤ Nat.sqrt (t*k) := by
    rw [Nat.le_sqrt]
    nlinarith only [Nat.mul_le_mul_right k ht.le]
  have hd : 8 * (t/16*(k+1)) ≤ t*k := by
    have hh := Nat.mul_le_mul (Nat.div_mul_le_self t 16) (by omega : k+1 ≤ 2*k)
    nlinarith only [hh]
  have hb : 8 * Nat.sqrt (t/16*(k+1)) ≤ 3 * (Nat.sqrt (t*k) + 1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have hu := Nat.lt_succ_sqrt (t*k)
    simp only [Nat.succ_eq_add_one] at hu
    nlinarith only [hd, hu, Nat.sqrt_le (t/16*(k+1)), Nat.zero_le (t*k)]
  omega

end PHCC

end PartTailArithmetic


/-! ## TailEstimate -/
section PartTailEstimate

/-!
# Estimating a Hamming weight near a threshold

Normalize a sample of M = ⌊n/64⌋+1 bits by the integer factor 64.
Its expected value after normalization lies between W and W + 64.
The permitted discrepancy grows with W once the threshold is far below W.
-/

namespace PHCC

private theorem sampling_mean {W n : ℕ} (hn : 0 < n) (hw : W ≤ n) :
    let μ := (W:ℝ) / n
    let M := n/64+1
    (W:ℝ) ≤ 64 * ((M:ℝ)*μ) ∧ 64 * ((M:ℝ)*μ) ≤ W + 64 := by
  let M := n/64+1
  have h₁ : (n:ℝ) ≤ 64*(M:ℝ) := by
    exact_mod_cast (show n ≤ 64*M by unfold M; omega)
  have h₂ : 64*(M:ℝ) ≤ (n:ℝ)+64 := by
    exact_mod_cast (show 64*M ≤ n+64 by unfold M; omega)
  have h₃ : (W:ℝ) ≤ n := by exact_mod_cast hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnn : (0:ℝ) ≤ W := by positivity
  change (W:ℝ) ≤ 64 * ((M:ℝ)*(W/n)) ∧ 64 * ((M:ℝ)*(W/n)) ≤ W + 64
  rw [← mul_assoc, ← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hn').mpr
    linarith only [mul_le_mul_of_nonneg_right h₁ hnn]
  · apply (div_le_iff₀ hn').mpr
    linarith only [mul_le_mul_of_nonneg_right h₂ hnn, h₃]

private theorem sampling_deviation {W t k u : ℕ} (hk : 1 ≤ k)
    (ht : 4194304*k < t) (hu : 1 ≤ u) (hcap : 1024*u ≤ t) (hsq : t*k ≤ u^2)
    {m : ℝ} (hmean : (W:ℝ) ≤ 64*m ∧ 64*m ≤ W+64) :
    ∃ T : ℝ, 0 < T ∧ 4 * (m+T) * ((k:ℝ)+2) ≤ T^2 ∧
      ∀ S : ℕ, |(S:ℝ)-m| < T →
        ((W ≤ 2*t ∧ W ≤ 64*S+256*u ∧ 64*S ≤ W+256*u) ∨
          (t ≤ W ∧ t+256*u ≤ 64*S)) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have htr : 4194304*(k:ℝ) < t := by exact_mod_cast ht
  have hur : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hc : 1024*(u:ℝ) ≤ t := by exact_mod_cast hcap
  have hsq' : (t:ℝ)*k ≤ (u:ℝ)^2 := by exact_mod_cast hsq
  obtain ⟨hl,hh⟩ := hmean
  by_cases hw : W ≤ 2*t
  · have hwr : (W:ℝ) ≤ 2*t := by exact_mod_cast hw
    refine ⟨2*u, by linarith, ?_, ?_⟩
    · have ha : m + 2*u ≤ (t:ℝ)/8 := by linarith
      have hb : (k:ℝ)+2 ≤ 3*k := by linarith
      have hmul := mul_le_mul ha hb (by positivity) (by positivity)
      linarith only [hmul,hsq',sq_nonneg (u:ℝ)]
    · intro S hS
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hS
      refine Or.inl ⟨hw,?_,?_⟩
      · exact_mod_cast (show (W:ℝ) ≤ 64*S+256*u by linarith)
      · exact_mod_cast (show 64*(S:ℝ) ≤ W+256*u by linarith)
  · have hwr : 2*(t:ℝ) < W := by exact_mod_cast lt_of_not_ge hw
    refine ⟨(W:ℝ)/256, by linarith, ?_, ?_⟩
    · have ha : m + W/256 ≤ (W:ℝ)/32 := by linarith
      have hb : (k:ℝ)+2 ≤ (W:ℝ)/8192 := by linarith
      have hmul := mul_le_mul ha hb (by positivity) (by positivity)
      linarith only [hmul]
    · intro S hS
      have h₁ := (abs_lt.mp hS).1
      refine Or.inr ⟨by omega,?_⟩
      exact_mod_cast (show (t:ℝ)+256*u ≤ 64*S by linarith)

/-- Count the sampled words whose rescaled estimate can lead to a
wrong answer in the truncated weight computation. -/
theorem tail_estimate {n t k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (ht : 4194304*k < t)
    (x : Bits n) :
    let W := ∑ i, (x i).toNat
    let r := 256*(Nat.sqrt (t*k)+k)
    2^(k+1) * (∑ w : Fin (n/64+1) → Fin n,
      let S := ∑ i, (x (w i)).toNat
      if ((W ≤ 2*t ∧ W ≤ 64*S+r ∧ 64*S ≤ W+r) ∨ (t ≤ W ∧ t+r ≤ 64*S)) then 0 else 1)
        ≤ Fintype.card (Fin (n/64+1) → Fin n) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let W := ∑ i, (x i).toNat
  let u := Nat.sqrt (t*k)+k
  let M := n/64+1
  let μ := (W:ℝ)/n
  have hw : W ≤ n := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Bool.toNat_le (x i))
    simpa [W] using h
  have hsq : t*k ≤ u^2 := (Nat.lt_succ_sqrt' (t*k)).le.trans
    (Nat.pow_le_pow_left (by unfold u; omega) 2)
  obtain ⟨T,hT,hb,hgood⟩ := sampling_deviation hk ht (by unfold u; omega : 1 ≤ u)
    (tail_radius hk ht) hsq (sampling_mean hn hw)
  have hμ : μ = (∑ i, ((x i).toNat : ℝ)) / Fintype.card (Fin n) := by
    simp [μ,W]
  have h := finite_tail_binary (k:=k+1) (fun i => (x i).toNat) (fun i => Bool.toNat_le _)
    (by decide) (Nat.succ_pos (n/64)) hμ hT (by
      simp only [Nat.cast_add,Nat.cast_one,Nat.succ_eq_add_one,mul_one,add_assoc,one_add_one_eq_two] at hb ⊢
      exact hb)
  refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)).trans h
  intro w _
  by_cases hdev : T ≤ |(∑ j, ((x (w j)).toNat:ℝ)) - (M:ℝ)*μ|
  · rw [ite_eq_left hdev]
    dsimp only
    split <;> omega
  · have hs := hgood (∑ i, (x (w i)).toNat) (by rw [Nat.cast_sum]; exact lt_of_not_ge hdev)
    dsimp only
    rw [ite_eq_left hs]
    exact Nat.zero_le _

end PHCC

end PartTailEstimate


/-! ## GapPoly -/
section PartGapPoly

/-!
# Decoding linear measurements over the prime field

For each possible tuple of measurements the product of equality indicators
has degree at most B(p−1). Summing the products with the desired outputs
as coefficients implements any decoder, including a threshold decision.
-/

namespace PHCC

open Finset

namespace GapPoly
open scoped Classical

variable {n d : ℕ} {K ι : Type} [CommRing K] [Fintype ι]

private theorem combine (f : ι → Bits n → K) (hf : ∀ i, Deg d (f i)) (a : ι → K) :
    Deg d (fun x => ∑ i, a i * f i x) := by
  suffices ∀ s : Finset ι, Deg d (fun x => ∑ i ∈ s, a i * f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Deg.const (n := n) (0:K)).mono (Nat.zero_le d)
  | @insert i s hi ih =>
    have h := (Deg.const (a i)).mul (hf i)
    rw [zero_add] at h
    simpa only [sum_insert hi] using h.add ih

private theorem product (f : ι → Bits n → K) (hf : ∀ i, Deg d (f i)) :
    Deg (Fintype.card ι * d) (fun x => ∏ i, f i x) := by
  suffices ∀ s : Finset ι, Deg (s.card * d) (fun x => ∏ i ∈ s, f i x) by
    simpa only [card_univ] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const (n := n) (1:K)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    simpa only [prod_insert hi] using (hf i).mul ih

private theorem eq_test {p : ℕ} [Fact p.Prime] (f : Bits n → ZMod p)
    (hf : Deg 1 f) (z : ZMod p) : Deg (p-1) (fun x => 1 - (f x - z)^(p-1)) := by
  have h : Deg 1 (fun x => f x - z) := by
    simpa only [sub_eq_add_neg] using hf.add ((Deg.const (-z)).mono (Nat.zero_le 1))
  have hpow (e : ℕ) : Deg e (fun x => (f x - z)^e) := by
    induction e with
    | zero => simpa using Deg.const (n := n) (1 : ZMod p)
    | succ e ih => simpa only [pow_succ] using ih.mul h
  have hneg := (Deg.const (-1 : ZMod p)).mul (hpow (p-1))
  rw [zero_add] at hneg
  simpa only [neg_one_mul, sub_eq_add_neg] using
    ((Deg.const (1:ZMod p)).mono (Nat.zero_le (p-1))).add hneg

end GapPoly

/-- Arbitrary postprocessing of B linear forms over the prime field. -/
theorem gap_poly (p : ℕ) [Fact p.Prime] {n B : ℕ}
    (a : Fin B → Fin n → ZMod p) (g : (Fin B → ZMod p) → ZMod p) :
    Deg (B*(p-1)) (fun x : Bits n =>
      g (fun j => ∑ i, a j i * ((x i).toNat : ZMod p))) := by
  let L (j : Fin B) (x : Bits n) := ∑ i, a j i * ((x i).toNat : ZMod p)
  have hL (j : Fin B) : Deg 1 (L j) :=
    GapPoly.combine (fun i x => ((x i).toNat : ZMod p)) (fun i => Deg.var i) (a j)
  let D (z : Fin B → ZMod p) (x : Bits n) := ∏ j, (1 - (L j x - z j)^(p-1))
  have hD (z : Fin B → ZMod p) : Deg (B*(p-1)) (D z) := by
    simpa only [Fintype.card_fin] using
      GapPoly.product _ (fun j => GapPoly.eq_test (L j) (hL j) (z j))
  have h := GapPoly.combine D hD g
  convert h using 1
  funext x
  let y := fun j => L j x
  change g y = ∑ z, g z * D z x
  rw [sum_eq_single y]
  · simp [D, y, ZMod.pow_card_sub_one]
  · intro z _ hz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
    have hne : L j x - z j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
    have hd : D z x = 0 := by
      unfold D
      apply prod_eq_zero (mem_univ j)
      rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
    rw [hd, mul_zero]
  · exact fun h => (h (mem_univ _)).elim

end PHCC

end PartGapPoly


/-! ## GapTest -/
section PartGapTest

/-!
# A one-sided guard for a short Hamming-weight tail

Each coordinate chooses a bucket and an independent zero-one coefficient.
Count the buckets with nonzero sum in the prime field. A single input bit
can change this count by at most one. To bound false acceptance we track
two to the negative of this count, averaging one coordinate at a time.
-/

namespace PHCC
namespace GapTest
open Finset

private abbrev Draw (B : ℕ) := Fin B × Bool
private abbrev Seed (B n : ℕ) := Fin n → Draw B

variable {n B p : ℕ} [Fact p.Prime]

private def nz (a : ZMod p) : ℕ := if a = 0 then 0 else 1

private def occupied (v : Fin B → ZMod p) : ℕ := ∑ j, nz (v j)

private noncomputable def potential (v : Fin B → ZMod p) : ℝ := (1/2:ℝ) ^ occupied v

private def coef (p : ℕ) (a : Draw B) (j : Fin B) : ZMod p :=
  if a.1 = j then ((a.2).toNat : ZMod p) else 0

private def state (p : ℕ) (w : Seed B n) (x : Bits n) (j : Fin B) : ZMod p :=
  ∑ i, coef p (w i) j * ((x i).toNat : ZMod p)

private def step (v : Fin B → ZMod p) (a : Draw B) (j : Fin B) : ZMod p :=
  coef p a j + v j

private lemma step_false (v : Fin B → ZMod p) (j : Fin B) : step v (j, false) = v := by
  funext i
  simp [step, coef]

private lemma occupied_le (v : Fin B → ZMod p) : occupied v ≤ B := by
  have h : ∀ i, nz (v i) ≤ 1 := by intro i; unfold nz; split <;> omega
  simpa [occupied] using sum_le_sum (s := univ) fun i _ => h i

private lemma occupied_step (v : Fin B → ZMod p) (a : Draw B) :
    occupied (step v a) + nz (v a.1) = occupied v + nz (step v a a.1) := by
  have h : ∑ i ∈ univ.erase a.1, nz (step v a i) = ∑ i ∈ univ.erase a.1, nz (v i) := by
    refine sum_congr rfl fun i hi => ?_
    have hne := (mem_erase.mp hi).1
    simp [step, coef, Ne.symm hne]
  unfold occupied
  rw [← sum_erase_add _ _ (mem_univ a.1), h, ← sum_erase_add univ (fun i => nz (v i))
    (mem_univ a.1)]
  omega

private lemma occupied_step_bounds (v : Fin B → ZMod p) (a : Draw B) :
    occupied (step v a) ≤ occupied v + 1 ∧ occupied v ≤ occupied (step v a) + 1 := by
  have h := occupied_step v a
  unfold nz at h
  split at h <;> split at h <;> omega

private lemma occupied_rise (v : Fin B → ZMod p) (j : Fin B) (hz : v j = 0) :
    occupied (step v (j,true)) = occupied v + 1 := by
  have h := occupied_step v (j,true)
  have h1 : step v (j,true) j = 1 := by simp [step, coef, hz]
  simpa only [hz, h1, nz, ite_true, one_ne_zero, ite_false, add_zero] using h

private lemma potential_pair (v : Fin B → ZMod p) (j : Fin B) :
    ∑ c : Bool, potential (step v (j,c)) ≤
      (3/2 + (3/2:ℝ) * nz (v j)) * potential v := by
  rw [Fintype.sum_bool, step_false]
  by_cases h : v j = 0
  · unfold potential
    rw [occupied_rise v j h, pow_succ]
    simp only [nz,h,ite_true,Nat.cast_zero]
    linarith
  · have hle := (occupied_step_bounds v (j,true)).2
    have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hle
    rw [pow_succ] at hpow
    unfold potential
    simp only [nz,ite_eq_right h,Nat.cast_one]
    linarith

/-- Drift below the cutoff, and a uniform additive bound above it. -/
private lemma potential_step (v : Fin B → ZMod p) {r : ℕ} (hr : 8*r ≤ B) :
    (∑ a : Draw B, potential (step v a)) ≤
      (Fintype.card (Draw B) : ℝ) * ((7/8) * potential v + 2 * (1/2:ℝ)^r) := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (fun j _ => potential_pair v j)).trans ?_
  have hsum : ∑ j, (3/2 + (3/2:ℝ) * nz (v j)) * potential v =
      (B * (3/2:ℝ) + 3/2 * (occupied v : ℝ)) * potential v := by
    rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, occupied, Nat.cast_sum]
  rw [hsum]
  simp only [Draw, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat]
  have hpot : 0 ≤ potential v := by unfold potential; positivity
  have hB : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ (1/2:ℝ)^r := by positivity
  by_cases h : occupied v ≤ r
  · have hle : 8 * (occupied v : ℝ) ≤ B := by exact_mod_cast (show 8*occupied v ≤ B by omega)
    linarith only [mul_le_mul_of_nonneg_right hle hpot,
      mul_nonneg hB hpot, mul_nonneg hB ht]
  · have hle : (occupied v : ℝ) ≤ B := by exact_mod_cast occupied_le v
    have hsmall : potential v ≤ (1/2:ℝ)^r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : r ≤ occupied v)
    linarith only [mul_le_mul_of_nonneg_right hle hpot, mul_le_mul_of_nonneg_left hsmall hB,
      mul_nonneg hB hpot, mul_nonneg hB ht]

private abbrev cons (a : Draw B) (w : Seed B n) : Seed B (n+1) :=
  Fin.cons (α := fun _ => Draw B) a w

private lemma seed_sum (g : Seed B (n+1) → ℝ) :
    ∑ w, g w = ∑ w : Seed B n, ∑ a : Draw B, g (cons a w) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => Draw B)).sum_comp g,
    Fintype.sum_prod_type, sum_comm]
  rfl

private lemma seed_card :
    (Fintype.card (Seed B (n+1)) : ℝ) =
      (Fintype.card (Draw B) : ℝ) * Fintype.card (Seed B n) := by
  simp only [Seed, Fintype.card_fun, Fintype.card_fin, Nat.pow_succ', Nat.cast_mul]

private lemma state_cons (p : ℕ) [Fact p.Prime] (a : Draw B) (w : Seed B n) (x : Bits (n+1)) :
    state p (cons a w) x =
      if x 0 then step (state p w (fun i => x i.succ)) a
      else state p w (fun i => x i.succ) := by
  funext j
  unfold state
  rw [Fin.sum_univ_succ]
  cases hx : x 0 <;> simp [cons, step]

private lemma occupancy_bound (p : ℕ) [Fact p.Prime] (x : Bits n) (w : Seed B n) :
    occupied (state p w x) ≤ ∑ i, (x i).toNat := by
  induction n with
  | zero => simp [state, occupied, nz]
  | succ n ih =>
    obtain ⟨⟨a,w'⟩,rfl⟩ := (Fin.consEquiv (n := n) (fun _ => Draw B)).surjective w
    change occupied (state p (cons a w') x) ≤ _
    rw [state_cons, Fin.sum_univ_succ]
    have h := ih (fun i => x i.succ) w'
    cases hx : x 0 with
    | false => simpa using h
    | true =>
      have hle := (occupied_step_bounds (state p w' (fun i => x i.succ)) a).1
      simp only [ite_true, Bool.toNat_true]
      omega

/-- Unnormalized first moment over the full finite random seed. -/
private lemma potential_sum (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 8*r ≤ B) (x : Bits n) :
    (∑ w : Seed B n, potential (state p w x)) ≤
      (Fintype.card (Seed B n) : ℝ) *
        ((7/8:ℝ)^(∑ i, (x i).toNat) + 16 * (1/2:ℝ)^r) := by
  induction n with
  | zero =>
    simp [state, potential, occupied, nz, Seed]
  | succ n ih =>
    rw [seed_sum, seed_card, Fin.sum_univ_succ, mul_assoc]
    have hh := ih (fun i => x i.succ)
    cases hx : x 0 with
    | false =>
      simp only [state_cons, hx, Bool.false_eq_true, ite_false, Bool.toNat_false,
        zero_add, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    | true =>
      simp only [state_cons, hx, ite_true, Bool.toNat_true]
      refine (sum_le_sum (fun w _ => potential_step (state p w (fun i => x i.succ)) hr)).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, pow_add, pow_one]
      linarith only [hh]

private lemma decay (q N : ℕ) (hq : 1 ≤ q) (hN : 64*q ≤ N) :
    (7/8:ℝ)^N + 16 * (1/2:ℝ)^(8*q) ≤ (1/2:ℝ)^q := by
  have h₁ : (7/8:ℝ)^N ≤ (1/2:ℝ)^(8*q) := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)
      (by omega : 8*(8*q) ≤ N)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have h₂ : (1/2:ℝ)^(8*q) ≤ (1/2:ℝ)^(q+7) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_add] at h₂
  linarith only [h₁, h₂, show 0 ≤ (1/2:ℝ)^q by positivity]

private lemma few_nonzero (p : ℕ) [Fact p.Prime] {t k : ℕ} (ht : 1 ≤ t) (x : Bits n)
    (hx : 64*(t+k) ≤ ∑ i, (x i).toNat) :
    2^k * (∑ w : Seed (64*(t+k)) n, if occupied (state p w x) < t then 1 else 0)
      ≤ Fintype.card (Seed (64*(t+k)) n) := by
  let B := 64*(t+k)
  let bad (w : Seed B n) : ℕ := if occupied (state p w x) < t then 1 else 0
  let N := Fintype.card (Seed B n)
  have hp : (1/2:ℝ)^t * ↑(∑ w, bad w) ≤ (N:ℝ) * (1/2:ℝ)^(t+k) := by
    have h₁ := potential_sum p (B := B) (by unfold B; omega : 8*(8*(t+k)) ≤ B) x
    have h₂ := mul_le_mul_of_nonneg_left (decay (t+k) _ (by omega) hx)
      (Nat.cast_nonneg (α := ℝ) N)
    refine le_trans ?_ (h₁.trans h₂)
    rw [Nat.cast_sum, mul_sum]
    refine sum_le_sum fun w _ => ?_
    unfold bad
    split
    · rename_i h
      rw [Nat.cast_one, mul_one]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
    · rw [Nat.cast_zero, mul_zero]
      unfold potential
      positivity
  have heq : (1/2:ℝ)^(t+k) * 2^k = (1/2:ℝ)^t := by
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  have hfinal : (2:ℝ)^k * ↑(∑ w, bad w) ≤ N := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (1/2:ℝ)^(t+k))).mp
    rw [← mul_assoc, heq, mul_comm _ (N:ℝ)]
    exact hp
  change 2^k * (∑ w, bad w) ≤ N
  exact_mod_cast hfinal

end GapTest

open GapTest in
/-- The guard always accepts weights below t and rejects weights at least
64(t+k) with pointwise failure probability at most 2^(-k). -/
theorem tail_guard (p : ℕ) [Fact p.Prime] (n t k : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, Deg (64*p^2*(t+k)) (P w)) ∧
      (∀ x : Bits n, (∑ i, (x i).toNat) < t → ∀ w, P w x = 1) ∧
      ∀ x : Bits n, 64*(t+k) ≤ (∑ i, (x i).toNat) →
        2^k * (∑ w, if P w x = 0 then 0 else 1) ≤ Fintype.card Ω := by
  let B := 64*(t+k)
  have hB : 0 < B := Nat.mul_pos (by decide) (Nat.add_pos_right t hk)
  let : NeZero B := ⟨hB.ne'⟩
  let g (v : Fin B → ZMod p) : ZMod p := if occupied v < t then 1 else 0
  let P (w : Seed B n) (x : Bits n) := g (state p w x)
  refine ⟨Seed B n, inferInstance, inferInstance, P, ?_, ?_, ?_⟩
  · intro w
    refine Deg.mono ?_ (gap_poly p (fun j i => coef p (w i) j) g)
    have hpow : p-1 ≤ p^2 := (Nat.sub_le p 1).trans (Nat.le_self_pow (by decide) p)
    exact (Nat.mul_le_mul_left B hpow).trans (by unfold B; rw [Nat.mul_right_comm])
  · intro x hx w
    exact ite_eq_left ((occupancy_bound p x w).trans_lt hx)
  · intro x hx
    refine le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)) (few_nonzero p ht x hx)
    intro w _
    by_cases h : occupied (state p w x) < t <;> simp [P, g, h]

end PHCC

end PartGapTest


/-! ## TailDegree -/
section PartTailDegree

/-!
# Simultaneous low-weight indicators

On each input a single finite random seed computes all indicators of the
weights below t, with error at most 2^(-k). The degree bound is independent
of the ambient number of variables.

For a large cutoff, sample n/64 + 1 positions with replacement and recurse
with cutoff t/16. An exact residue and the scaled sample count identify
the integer count near the lower tail. At high weight the sample rejects
every candidate. For a small cutoff a polynomial gap test suffices in
place of sampling.
-/
namespace PHCC
namespace TailDegree

open Finset
variable {p n k t d : ℕ}

private abbrev wt (x : Bits n) := ∑ i, (x i).toNat
private abbrev Good (P : ℕ → Bits n → ZMod p) (x : Bits n) (t : ℕ) :=
  ∀ j : Fin t, P j.val x = if wt x = j.val then 1 else 0

private abbrev Solution (p n t k d : ℕ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → ℕ → Bits n → ZMod p),
    (∀ w j, Deg d (P w j)) ∧
    ∀ x, 2^k * (∑ w, if Good (P w) x t then 0 else 1) ≤ Fintype.card Ω

private def cost (p t k : ℕ) := 1000000000*p^2*(Nat.sqrt (t*k)+k)

private theorem near_equal {a b q r c : ℕ} (hq : 2*r < q)
    (ha : a ≤ c+r) (ha' : c ≤ a+r) (hb : b ≤ c+r) (hb' : c ≤ b+r)
    (he : a % q = b % q) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have hd := (Nat.modEq_iff_dvd' h.le).mp he
    have hl := Nat.le_of_dvd (by omega : 0 < b-a) hd
    omega
  · exact h
  · have hd := (Nat.modEq_iff_dvd' h.le).mp he.symm
    have hl := Nat.le_of_dvd (by omega : 0 < a-b) hd
    omega

private abbrev Accurate (v r w t : ℕ) :=
  (w ≤ 2*t ∧ w ≤ 64*v+r ∧ 64*v ≤ w+r) ∨ (t ≤ w ∧ t+r ≤ 64*v)

/-- The sample count v selects an interval about 64v. An exact residue
in this interval pins down the weight, provided the proposed j is small. -/
private theorem decode {v w j q r : ℕ} (ht : 128 ≤ t) (hr : 4*r ≤ t)
    (hq : 2*r < q) (hj : j < t) (h : Accurate v r w t) :
    (w % q = j % q ∧ v < t/16 ∧ j ≤ 64*v+r ∧ 64*v ≤ j+r) ↔ w = j := by
  rcases h with ⟨_, h₁, h₂⟩ | ⟨_, _⟩
  · constructor
    · rintro ⟨he, _, h₃, h₄⟩
      exact near_equal hq h₁ h₂ h₃ h₄ he
    · rintro rfl
      exact ⟨rfl, by omega, h₁, h₂⟩
  · omega

private abbrev Window (r j i : ℕ) := j ≤ 64*i+r ∧ 64*i ≤ j+r

/-- The sum over the selected window is a linear operation on the
truncated indicators from the smaller instance. -/
private theorem sum_in_window (P : ℕ → Bits n → ZMod p) (x : Bits n)
    (h : Good P x t) (r j : ℕ) :
    (∑ i : Fin t, if Window r j i.val then P i.val x else 0) =
      if wt x < t ∧ Window r j (wt x) then 1 else 0 := by
  by_cases hx : wt x < t
  · let i₀ : Fin t := ⟨_,hx⟩
    rw [sum_eq_single_of_mem i₀ (mem_univ _), h i₀]
    · simp [i₀, hx]
    · intro i _ hi
      have hne : wt x ≠ i.val := fun he => hi (Fin.ext he.symm)
      simp [h i, hne]
  · rw [sum_eq_zero]
    · simp [hx]
    · intro i _
      have hne : wt x ≠ i.val := by omega
      simp [h i, hne]

private def refineCount {m : ℕ} (t r a : ℕ) (P : ℕ → Bits m → ZMod p)
    (e : Fin m → Fin n) (j : ℕ) (x : Bits n) : ZMod p :=
  (if wt x % p^a = j % p^a then 1 else 0) *
    ∑ i : Fin (t/16), if Window r j i.val then P i.val (fun l => x (e l)) else 0

private theorem refine_degree [Fact p.Prime] {m : ℕ} (t r a : ℕ)
    (P : ℕ → Bits m → ZMod p) (h : ∀ i, Deg d (P i)) (e : Fin m → Fin n) (j : ℕ) :
    Deg (p^a+d) (refineCount t r a P e j) := by
  refine Deg.mul (deg_mod_indicator p n a j)
    (Deg.sum (fun (i : Fin (t/16)) (x : Bits n) =>
      if Window r j i.val then P i.val (fun l => x (e l)) else 0) ?_)
  intro i
  by_cases hi : Window r j i.val
  · simpa only [ite_eq_left hi] using (h i.val).rename e
  · simpa only [ite_eq_right hi] using
      (Deg.mono (Nat.zero_le d) (Deg.const (n := n) (0 : ZMod p)))

private theorem refine_good {m r a : ℕ} (ht : 128 ≤ t) (hr : 4*r ≤ t) (hq : 2*r < p^a)
    (P : ℕ → Bits m → ZMod p) (e : Fin m → Fin n) (x : Bits n)
    (he : Accurate (wt (fun i => x (e i))) r (wt x) t)
    (hp : Good P (fun i => x (e i)) (t/16)) : Good (refineCount t r a P e) x t := by
  intro j
  rw [refineCount, sum_in_window P _ hp]
  have heq := decode ht hr hq j.isLt he
  unfold Window
  by_cases heq' : wt x % p^a = j.val % p^a <;> simp [← heq, heq']

/-- If the first seed succeeds and the second succeeds conditionally on
the first, the output succeeds. The conditional bound is uniform. -/
private theorem combine_errors {A B : Type} [Fintype A] [Fintype B]
    (E : A → ℕ) (F : A → B → ℕ) (G : A × B → ℕ)
    (hE : 2^(k+1)*(∑ i, E i) ≤ Fintype.card A)
    (hF : ∀ i, 2^(k+1)*(∑ j, F i j) ≤ Fintype.card B)
    (hG : ∀ i j, G (i,j) ≤ E i + F i j) :
    2^k * (∑ w, G w) ≤ Fintype.card (A × B) := by
  have hf := sum_le_sum (s := univ) fun i _ => hF i
  rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at hf
  have he := Nat.mul_le_mul_left (Fintype.card B) hE
  rw [Nat.mul_left_comm, Nat.mul_comm (Fintype.card B) (Fintype.card A)] at he
  have hg := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hG i j
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hg
  have hx := Nat.mul_le_mul_left (2^(k+1)) hg
  rw [Nat.mul_add] at hx
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  rw [pow_succ', Nat.mul_assoc] at hx
  rw [pow_succ'] at he hf
  omega

private theorem step_cost [Fact p.Prime] (hk : 1 ≤ k) (ht : 4194304*k < t)
    {q : ℕ} (hq : q ≤ p*(2*(256*(Nat.sqrt (t*k)+k))+1)) :
    q + cost p (t/16) (k+1) ≤ cost p t k := by
  let B := Nat.sqrt (t*k)+k
  have hpp : p ≤ p^2 := Nat.le_self_pow (by decide) _
  have h₁ : q ≤ 513*p^2*B := by
    refine hq.trans ?_
    have h' : 2*(256*(Nat.sqrt (t*k)+k))+1 ≤ 513*B := by unfold B; omega
    exact (Nat.mul_le_mul hpp h').trans (by ring_nf; exact le_rfl)
  have h₂ := Nat.mul_le_mul_left (1000000000*p^2) (tail_shrink hk ht)
  unfold cost
  unfold B at h₁
  nlinarith only [h₁, h₂, Nat.zero_le (p^2*(Nat.sqrt (t*k)+k))]

private theorem base_cost [Fact p.Prime] (hk : 1 ≤ k) (ht : t ≤ 4194304*k)
    {q : ℕ} (hq : q ≤ p*(64*(t+1+k)+1)) :
    q + 64*p^2*(t+1+k) ≤ cost p t k := by
  have hpp : p ≤ p^2 := Nat.le_self_pow (by decide) _
  have h₁ := hq.trans (Nat.mul_le_mul_right _ hpp)
  have h₂ := Nat.mul_le_mul_left (p^2) (by omega : t+1+k ≤ 4194306*k)
  have h₃ := Nat.mul_le_mul_left (p^2) hk
  unfold cost
  nlinarith only [h₁, h₂, h₃, Nat.zero_le (p^2*Nat.sqrt (t*k)), Nat.zero_le (p^2*k)]

private theorem zero_length (p t k : ℕ) : Solution p 0 t k (cost p t k) := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ j _ => if 0 = j then 1 else 0,
    fun _ j => Deg.mono (Nat.zero_le _) (Deg.const _), ?_⟩
  intro x
  have h : wt x = 0 := by simp [wt]
  simp [Good, h]

private theorem step [Fact p.Prime] (hn : 0 < n) (hk : 1 ≤ k) (ht : 4194304*k < t)
    (ih : Solution p (n/64+1) (t/16) (k+1) (cost p (t/16) (k+1))) :
    Solution p n t k (cost p t k) := by
  let r := 256*(Nat.sqrt (t*k)+k)
  have hr : 4*r ≤ t := by unfold r; have := tail_radius hk ht; omega
  obtain ⟨a,hq,hq'⟩ := prime_cover p (2*r) Fact.out
  obtain ⟨Ω,hΩ,hne,P,hP,herr⟩ := ih
  let M := n/64+1
  let A := Fin M → Fin n
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Q := fun w : A × Ω => refineCount t r a (P w.2) w.1
  refine ⟨A × Ω, inferInstance, inferInstance, Q, ?_, ?_⟩
  · intro w j
    exact Deg.mono (step_cost hk ht hq') (refine_degree _ _ _ _ (hP w.2) _ _)
  · intro x
    let sample := fun (e : A) (i : Fin M) => x (e i)
    let E := fun e : A => if Accurate (wt (sample e)) r (wt x) t then 0 else 1
    let B := fun (e : A) w => if Good (P w) (sample e) (t/16) then 0 else 1
    have hE : 2^(k+1)*(∑ e, E e) ≤ Fintype.card A := tail_estimate hn hk ht x
    refine combine_errors E B (fun w => if Good (Q w) x t then 0 else 1) hE
      (fun i => herr (sample i)) ?_
    intro e w
    by_cases he : Accurate (wt (sample e)) r (wt x) t
    · by_cases he' : Good (P w) (sample e) (t/16)
      · have hg : Good (Q (e,w)) x t := refine_good (by omega) hr hq _ e x he he'
        rw [ite_eq_left hg]
        exact Nat.zero_le _
      · unfold B
        rw [ite_eq_right he']
        split <;> omega
    · unfold E
      rw [ite_eq_right he]
      split <;> omega

private theorem base [Fact p.Prime] (n : ℕ) (hk : 1 ≤ k) (ht : t ≤ 4194304*k) :
    Solution p n t k (cost p t k) := by
  let m := 64*(t+1+k)
  obtain ⟨a,hq,hq'⟩ := prime_cover p m Fact.out
  obtain ⟨Ω,hΩ,hne,P,hP,haccept,hreject⟩ := tail_guard p n (t+1) k (by omega) hk
  let Q := fun (w : Ω) (j : ℕ) (x : Bits n) =>
    (if wt x % p^a = j % p^a then 1 else 0) * P w x
  refine ⟨Ω,hΩ,hne,Q,?_,?_⟩
  · intro w j
    exact Deg.mono (base_cost hk ht hq') (Deg.mul (deg_mod_indicator p n a j) (hP w))
  · intro x
    have htm : t < m := by unfold m; omega
    by_cases hm : wt x < m
    · have good (w : Ω) : Good (Q w) x t := by
        intro j
        unfold Q
        rw [Nat.mod_eq_of_lt (by omega : wt x < p^a),
          Nat.mod_eq_of_lt (by omega : j.val < p^a)]
        by_cases hj : wt x = j.val
        · simp [hj, haccept x (show wt x < t+1 by omega) w]
        · simp [hj]
      simp only [ite_eq_left (good _), sum_const_zero, mul_zero, Nat.zero_le]
    · refine (Nat.mul_le_mul_left _ (sum_le_sum ?_)).trans
        (hreject x (show m ≤ wt x by omega))
      intro w _
      by_cases hw : P w x = 0
      · have hgood : Good (Q w) x t := by
          intro j
          have hne : wt x ≠ j.val := by omega
          simp [Q, hw, hne]
        rw [ite_eq_left hgood]
        exact Nat.zero_le _
      · rw [ite_eq_right hw]
        split <;> omega

private theorem solve (p : ℕ) [Fact p.Prime] (n t k : ℕ) (hk : 1 ≤ k) :
    Solution p n t k (cost p t k) := by
  by_cases hn : n = 0
  · subst n
    exact zero_length _ _ _
  by_cases ht : t ≤ 4194304*k
  · exact base n hk ht
  · exact step (by omega) hk (by omega) (solve p (n/64+1) (t/16) (k+1) (by omega))
termination_by t
decreasing_by omega

end TailDegree

/-- Uniform finite random polynomials computing all weight indicators below
t simultaneously. The integer square root is rounded down. -/
theorem tail_degree (p : ℕ) [Fact p.Prime] :
    ∃ C : ℕ, ∀ (n t k : ℕ), 1 ≤ k →
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → ℕ → Bits n → ZMod p),
        (∀ w j, Deg (C*(Nat.sqrt (t*k)+k)) (P w j)) ∧
        ∀ x, 2^k * (∑ w, if ∀ j : Fin t, P w j.val x =
          (if (∑ i, (x i).toNat) = j.val then 1 else 0) then 0 else 1) ≤ Fintype.card Ω :=
  ⟨1000000000*p^2, TailDegree.solve p⟩

end PHCC

end PartTailDegree


/-! ## AssembleDegree -/
section PartAssembleDegree

/-!
# Probabilistic degree from a central prime-power period

Use exact residue indicators for the periodic part. Correct the two tails
using the same random seed on the input and its complement. In an overlap,
only the lower tail supplies the correction. This convention covers an
empty middle interval as well as a trim of zero.
-/

namespace PHCC

open Finset

/-- Finite uniform pointwise probabilistic degree, with error at most 2^(-k). -/
def PDegreeAt (p : ℕ) [Fact p.Prime] {n : ℕ} (d k : ℕ) (f : Bits n → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
    (∀ w, Deg d (P w)) ∧
    ∀ x, 2^k * (∑ w, if P w x = ((f x).toNat : ZMod p) then 0 else 1) ≤ Fintype.card Ω

theorem PDegreeAt.mono {p n d k d' k' : ℕ} [Fact p.Prime] {f : Bits n → Bool}
    (h : PDegreeAt p d k f) (hd : d ≤ d') (hk : k' ≤ k) : PDegreeAt p d' k' f := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  exact ⟨Ω,hΩ,hne,P,fun w => Deg.mono hd (hP w),
    fun x => (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)).trans (he x)⟩

/-- Restriction to a single residue class divides the period by the stride. -/
theorem Central.stride {F : ℕ → Bool} {n t s q r : ℕ}
    (h : Central F n t (s*q)) (hr : r < s) (hs : 0 < s) (ht : 0 < t) :
    Central (fun w => F (r+s*w)) ((n-r)/s) t q := by
  intro j hj hj'
  have ha := (Nat.le_div_iff_mul_le hs).mp hj'
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add] at ha
  have hb : t ≤ s*t := Nat.le_mul_of_pos_left t hs
  have hc : j ≤ s*j := Nat.le_mul_of_pos_left j (Nat.zero_lt_of_lt hr)
  dsimp only
  rw [Nat.mul_add, ← Nat.add_assoc]
  exact h (r+s*j) (by omega) (by omega)

/-- Substituting the complement of every input preserves the degree bound. -/
theorem Deg.complement {n d : ℕ} {K : Type} [CommRing K] {f : Bits n → K}
    (h : Deg d f) : Deg d (fun x : Bits n => f (fun i => !(x i))) := by
  induction h with
  | const c => exact Deg.const c
  | var i =>
    have hl := Deg.mul (Deg.const (-1:K)) (Deg.var i)
    rw [zero_add] at hl
    convert Deg.add (Deg.mono (Nat.zero_le 1) (Deg.const (1:K))) hl using 1
    funext x
    cases hi : x i <;> simp [hi]
  | add _ _ h₁ h₂ => exact Deg.add h₁ h₂
  | mul _ _ h₁ h₂ => exact Deg.mul h₁ h₂
  | mono h _ ih => exact Deg.mono h ih

namespace AssembleDegree

variable {n t q d p : ℕ}

private abbrev wt (x : Bits n) := ∑ i, (x i).toNat
private abbrev flip (x : Bits n) : Bits n := fun i => !(x i)

private lemma wt_flip (x : Bits n) : wt x + wt (flip x) = n := by
  have hb (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl
  simp only [wt, flip, ← sum_add_distrib, hb, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

private lemma central_forward {F : ℕ → Bool} (hc : Central F n t q)
    {i j : ℕ} (hi : t ≤ i) (hj : j+t ≤ n) (hle : i ≤ j)
    (hm : i ≡ j [MOD q]) : F i = F j := by
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hle).mp hm
  have he : j = i + q*u := by omega
  rw [he] at hj ⊢
  clear hu he hm hle
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, ← add_assoc] at hj ⊢
    exact (ih (by omega)).trans (hc _ (by omega) hj)

/-- Choose one value per residue, including residues absent from the middle. -/
private lemma table {F : ℕ → Bool} (hc : Central F n t q) :
    ∃ H : ℕ → Bool, ∀ i, t ≤ i → i+t ≤ n → F i = H (i%q) := by
  classical
  refine ⟨fun r => decide (∃ j, t ≤ j ∧ j+t ≤ n ∧ j%q = r ∧ F j = true), ?_⟩
  intro i hi hi'
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · exact fun h => ⟨i,hi,hi',rfl,h⟩
  · rintro ⟨j,hj,hj',he,hF⟩
    apply Eq.trans _ hF
    rcases le_total i j with hij | hji
    · exact central_forward hc hi hj' hij he.symm
    · exact (central_forward hc hj hi' hji he).symm

private def combine (t : ℕ) (L : ℕ → ZMod p) (P : ℕ → Bits n → ZMod p)
    (x : Bits n) : ZMod p := ∑ j : Fin t, L j.val * P j.val x

private lemma combine_deg (t : ℕ) (L : ℕ → ZMod p) (P : ℕ → Bits n → ZMod p)
    (hp : ∀ j, Deg d (P j)) : Deg d (combine t L P) := by
  apply Deg.sum (fun j : Fin t => fun x => L j.val * P j.val x)
  intro j
  simpa only [zero_add] using Deg.mul (Deg.const (L j.val)) (hp j.val)

private lemma combine_eval (t i : ℕ) (L : ℕ → ZMod p) (P : ℕ → Bits n → ZMod p)
    (x : Bits n) (h : ∀ j : Fin t, P j.val x = if i = j.val then 1 else 0) :
    combine t L P x = if i < t then L i else 0 := by
  unfold combine
  by_cases hi : i < t
  · let j₀ : Fin t := ⟨i, hi⟩
    rw [sum_eq_single_of_mem j₀ (mem_univ _), h j₀]
    · simp [j₀, hi]
    · intro j _ hj
      have hne : i ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [h j, hne]
  · rw [sum_eq_zero]
    · simp [hi]
    · intro j _
      have hne : i ≠ j.val := by omega
      simp [h j, hne]

private lemma periodic_deg (p : ℕ) [Fact p.Prime] (n a : ℕ) (H : ℕ → ZMod p) :
    Deg (p^a) (fun x : Bits n => H (wt x % p^a)) := by
  let P (j : ℕ) (x : Bits n) : ZMod p := if wt x % p^a = j % p^a then 1 else 0
  have h := combine_deg (p^a) H P (fun j => deg_mod_indicator p n a j)
  convert h using 1
  funext x
  have hlt := Nat.mod_lt (wt x) (pow_pos (Fact.out : Nat.Prime p).pos a)
  rw [combine_eval (p^a) (wt x % p^a) H P x, ite_eq_left hlt]
  intro j
  unfold P
  rw [Nat.mod_eq_of_lt j.isLt]

private lemma budget {k : ℕ} (hk : 1 ≤ k) (C t q : ℕ) :
    q + C * (Nat.sqrt (t*(k+2)) + (k+2)) ≤
      (5*C+1) * (Nat.sqrt (t*k) + k + q) := by
  have hs : Nat.sqrt (t*(k+2)) ≤ 2*(Nat.sqrt (t*k)+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have hu := Nat.lt_succ_sqrt (t*k)
    simp only [Nat.succ_eq_add_one] at hu
    nlinarith only [hu, Nat.sqrt_le (t*(k+2)), Nat.mul_le_mul_left t hk, Nat.zero_le t]
  have hmul := Nat.mul_le_mul_left C (by omega :
    Nat.sqrt (t*(k+2)) + (k+2) ≤ 5*(Nat.sqrt (t*k) + k + q))
  nlinarith only [hmul, Nat.zero_le (Nat.sqrt (t*k)), Nat.zero_le k]

private abbrev Good (t : ℕ) (P : ℕ → Bits n → ZMod p) (x : Bits n) :=
  ∀ j : Fin t, P j.val x = if wt x = j.val then 1 else 0

/-- The lower tail wins any overlap. This makes the two corrections
disjoint even if the middle contains no weights at all. -/
private lemma assemble {Ω : Type} [Fintype Ω] [Nonempty Ω] [Fact p.Prime]
    (a k : ℕ) (F : ℕ → Bool) (hc : Central F n t (p^a))
    (P : Ω → ℕ → Bits n → ZMod p) (hP : ∀ w j, Deg d (P w j))
    (he : ∀ x, 2^(k+2) * (∑ w, if Good t (P w) x then 0 else 1) ≤ Fintype.card Ω) :
    PDegreeAt p (p^a + d) (k+1) (fun x : Bits n => F (wt x)) := by
  obtain ⟨H, hH⟩ := table hc
  let M (i : ℕ) : ZMod p := ((H i).toNat : ZMod p)
  let L (i : ℕ) : ZMod p := ((F i).toNat : ZMod p) - M (i % p^a)
  let R (i : ℕ) : ZMod p := if t ≤ n-i then L (n-i) else 0
  let Q (w : Ω) (x : Bits n) : ZMod p := M (wt x % p^a) +
    (combine t L (P w) x + combine t R (P w) (flip x))
  have correct (x : Bits n) (w : Ω) (hl : Good t (P w) x) (hr : Good t (P w) (flip x)) :
      Q w x = ((F (wt x)).toNat : ZMod p) := by
    unfold Q
    rw [combine_eval t (wt x) _ _ _ hl, combine_eval t (wt (flip x)) _ _ _ hr]
    have hsum := wt_flip x
    have hz : n - wt (flip x) = wt x := by omega
    by_cases hleft : wt x < t
    · have hR : R (wt (flip x)) = 0 := by simp [R,hz,not_le.mpr hleft]
      simp only [ite_eq_left hleft,hR,ite_self,add_zero,L]
      ring
    · by_cases hright : wt (flip x) < t
      · simp only [ite_eq_right hleft, ite_eq_left hright, zero_add, R, hz,
          ite_eq_left (not_lt.mp hleft), L]
        ring
      · simp only [ite_eq_right hleft, ite_eq_right hright, add_zero]
        rw [hH (wt x) (by omega) (by omega)]
  refine ⟨Ω,inferInstance,inferInstance,Q,?_,?_⟩
  · intro w
    have hl := combine_deg t L (P w) (hP w)
    have hr := (combine_deg t R (P w) (hP w)).complement
    exact Deg.add (Deg.mono (Nat.le_add_right _ _) (periodic_deg p n a M))
      (Deg.mono (Nat.le_add_left _ _) (Deg.add hl hr))
  · intro x
    let bad (z : Bits n) (w : Ω) : ℕ := if Good t (P w) z then 0 else 1
    have h₁ : 2^(k+2) * (∑ w, bad x w) ≤ Fintype.card Ω := he x
    have h₂ : 2^(k+2) * (∑ w, bad (flip x) w) ≤ Fintype.card Ω := he (flip x)
    refine le_trans (b := 2^(k+1) * ∑ w, (bad x w + bad (flip x) w)) ?_ ?_
    · refine Nat.mul_le_mul_left _ (sum_le_sum fun w _ => ?_)
      by_cases hl : Good t (P w) x
      · by_cases hr : Good t (P w) (flip x)
        · rw [ite_eq_left (correct x w hl hr)]
          exact Nat.zero_le _
        · unfold bad
          rw [ite_eq_right hr]
          split <;> omega
      · unfold bad
        rw [ite_eq_right hl]
        split <;> omega
    · rw [sum_add_distrib, mul_add]
      rw [pow_succ, mul_comm _ 2, mul_assoc] at h₁ h₂
      omega

end AssembleDegree

/-- A prime-power period on the trimmed interval gives a pointwise
probabilistic degree bound independent of the ambient input length. -/
theorem central_degree (p : ℕ) [Fact p.Prime] :
    ∃ C : ℕ, ∀ (n t k a : ℕ) (F : ℕ → Bool), 1 ≤ k → Central F n t (p^a) →
      PDegreeAt p (C*(Nat.sqrt (t*k)+k+p^a)) (k+1)
        (fun x : Bits n => F (∑ i, (x i).toNat)) := by
  obtain ⟨C,hC⟩ := tail_degree p
  refine ⟨5*C+1, ?_⟩
  intro n t k a F hk hc
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := hC n t (k+2) (by omega)
  exact (AssembleDegree.assemble a k F hc P hP he).mono
    (AssembleDegree.budget hk C t (p^a)) le_rfl

end PHCC

end PartAssembleDegree


/-! ## RealAccuracy -/
section PartRealAccuracy

/-!
# Real error parameters and dyadic accuracy

The real-parameter definitions use the original rank and degree budgets.
The rank simulation rounds log rank up and log inverse error down. The
degree construction uses one further bit of accuracy before rounding back.
-/

namespace PHCC

/-- Uniform finite-seed probabilistic rank with pointwise error at most ε.
Each matrix has rank at most b. -/
def PRankEps {X Y : Type} [Fintype X] [Fintype Y] (p : ℕ) [Fact p.Prime]
    (b : ℕ) (ε : ℝ) (f : X → Y → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
    (∀ w, (P w).rank ≤ b) ∧ ∀ x y,
      ((∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1 : ℕ) : ℝ)
        ≤ ε * Fintype.card Ω

/-- Uniform finite-seed probabilistic degree with pointwise error at most ε. -/
def PDegreeEps (p : ℕ) [Fact p.Prime] {n : ℕ} (d : ℕ) (ε : ℝ)
    (f : Bits n → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
    (∀ w, Deg d (P w)) ∧ ∀ x,
      ((∑ w, if P w x = ((f x).toNat : ZMod p) then 0 else 1 : ℕ) : ℝ)
        ≤ ε * Fintype.card Ω

variable {X Y : Type} [Fintype X] [Fintype Y] {p b r k n d : ℕ} [Fact p.Prime]
    {ε : ℝ} {f : X → Y → Bool}

namespace PRankEps

private theorem rank_exponent (b : ℕ) :
    ∃ r : ℕ, b ≤ 2^r ∧ (r:ℝ) ≤ 2 * Real.logb 2 (1+(b:ℝ)) := by
  by_cases hb : b = 0
  · subst b
    exact ⟨0, by decide, by simp⟩
  refine ⟨(Nat.log 2 b).succ, (Nat.lt_pow_succ_log_self (by decide) _).le, ?_⟩
  have h₁ : (1:ℝ) ≤ Real.logb 2 (1+(b:ℝ)) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
    rw [Real.rpow_one]
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast (Nat.pos_of_ne_zero hb)
    linarith
  have h₂ : (Nat.log 2 b : ℝ) ≤ Real.logb 2 (1+(b:ℝ)) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.pow_log_le_self 2 hb).trans (Nat.le_add_left b 1)
  rw [Nat.cast_succ]
  linarith

private theorem round (h : PRankEps p b ε f) (hr : b ≤ 2^r)
    (hε : ε ≤ 1/3) (hk : (2:ℝ)^k * ε ≤ 1) : PRankAt p r k f := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  refine ⟨Ω,hΩ,hne,P,fun w => (hP w).trans hr, ?_⟩
  intro x y
  let c := max 3 (2^k : ℕ)
  have hc : (c:ℝ) * ε ≤ 1 := by
    unfold c
    rcases le_total 3 (2^k : ℕ) with hle | hle
    · rw [max_eq_right hle]
      exact_mod_cast hk
    · rw [max_eq_left hle]
      norm_num
      linarith
  have hbound : (c:ℝ) * (ε * Fintype.card Ω) ≤ Fintype.card Ω := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans_eq (one_mul _)
  have he' := (mul_le_mul_of_nonneg_left (he x y) (Nat.cast_nonneg c)).trans hbound
  exact_mod_cast he'

/-- Round the logarithms in opposite directions. The rounded rank is an
upper bound and the dyadic error still accommodates the given distribution. -/
theorem dyadic (h : PRankEps p b ε f) (hε : 0 < ε) (hε' : ε ≤ 1/3) :
    ∃ r k : ℕ, PRankAt p r k f ∧ 1 ≤ k ∧ 1/(2:ℝ)^(k+1) ≤ ε ∧
      (r:ℝ) ≤ 2 * Real.logb 2 (1+(b:ℝ)) ∧ (k:ℝ) ≤ Real.logb 2 (1/ε) := by
  obtain ⟨r,hr,hr'⟩ := rank_exponent b
  let k := ⌊Real.logb 2 (1/ε)⌋₊
  have h₁ : (1:ℝ) ≤ Real.logb 2 (1/ε) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
    rw [Real.rpow_one, le_div_iff₀ hε]
    linarith
  have hk : (k:ℝ) ≤ Real.logb 2 (1/ε) := Nat.floor_le (by linarith)
  have h₂ : (2:ℝ)^k * ε ≤ 1 := by
    rw [← le_div_iff₀ hε, ← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mp hk
  refine ⟨r,k,h.round hr hε' h₂,Nat.le_floor (by simpa using h₁),?_,hr',hk⟩
  have h₃ : Real.logb 2 (1/ε) < ((k+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast,
    div_lt_iff₀ hε] at h₃
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h₃.le

theorem third (h : PRankEps p b (1/3) f) :
    ∃ r : ℕ, PRankAt p r 1 f ∧ (r:ℝ) ≤ 2 * Real.logb 2 (1+(b:ℝ)) := by
  obtain ⟨r,hr,hr'⟩ := rank_exponent b
  exact ⟨r,h.round hr le_rfl (by norm_num),hr'⟩

/-- At rank zero every outcome is identically zero. -/
theorem zero (h : PRankEps p 0 ε f) (hε : ε ≤ 1/3) : ∀ x y, f x y = false := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  intro x y
  have hz (w : Ω) : P w x y = 0 := by
    obtain ⟨u,v,huv⟩ := rk_decompose (P w)
    rw [huv]
    exact Finset.sum_eq_zero (fun i _ => False.elim
      (Nat.not_lt_zero i.val (i.isLt.trans_le (hP w))))
  cases hf : f x y with
  | false => rfl
  | true =>
    have he' := he x y
    simp [hf, hz] at he'
    have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have hlt := mul_lt_mul_of_pos_right (show ε < 1 by linarith) hc
    linarith

end PRankEps

theorem PDegreeAt.of_dyadic {g : Bits n → Bool} (h : PDegreeAt p d (k+1) g)
    (hε : 1/(2:ℝ)^(k+1) ≤ ε) : PDegreeEps p d ε g := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  refine ⟨Ω,hΩ,hne,P,hP,?_⟩
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (Fintype.card Ω)))
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast he x

end PHCC

end PartRealAccuracy


/-! ## ZeroProfile -/
section PartZeroProfile

/-!
# Zero matrices and deterministic degree witnesses

A gadget depending on both parties realizes every weight from zero to n.
If its lift vanishes, each strided subprofile is constant. A subprofile
starting beyond the original length has no input bits and takes the one
value at its starting index.
-/

namespace PHCC

/-- Every weight is attainable, even with Bob using just one symbol. -/
theorem DependsOnBoth.realize_weight {X Y : Type} {g : X → Y → Bool}
    (hg : DependsOnBoth g) {n k : ℕ} (hk : k ≤ n) :
    ∃ (a : Fin n → X) (b : Fin n → Y), gadgetWeight g a b = k := by
  obtain ⟨x,x',y,hxy⟩ := hg.1
  let u : Bool → X := fun z => if g x y = z then x else x'
  have hu : ∀ z, g (u z) y = z := by
    intro z
    unfold u
    split
    · assumption
    · rename_i hne
      exact (show ∀ v w z : Bool, v ≠ w → v ≠ z → w = z from by decide) _ _ _ hxy hne
  let e : (Fin k ⊕ Fin (n-k)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  refine ⟨fun i => Sum.elim (fun _ => u true) (fun _ => u false) (e.symm i),
    fun _ => y, ?_⟩
  unfold gadgetWeight
  rw [← e.sum_comp]
  simp [Fintype.sum_sum_type, hu]

/-- Vanishing of the lift forces degree zero on each strided subprofile. -/
theorem zero_profile (p : ℕ) [Fact p.Prime] {X Y : Type} {g : X → Y → Bool}
    {F : ℕ → Bool} {n : ℕ} (hg : DependsOnBoth g)
    (h : ∀ x y, Lift g F n x y = false) (i s : ℕ) (hs : 0 < s) :
    Deg 0 (fun x : Bits ((n-i)/s) =>
      ((F (i+s*(∑ j, (x j).toNat))).toNat : ZMod p)) := by
  have hzero (w : ℕ) (hw : w ≤ n) : F w = false := by
    obtain ⟨a,b,he⟩ := hg.realize_weight hw
    exact he ▸ (show F (gadgetWeight g a b) = false from h a b)
  convert Deg.const (n := (n-i)/s) ((F i).toNat : ZMod p) using 1
  funext x
  have hwt : (∑ j, (x j).toNat) ≤ (n-i)/s := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => Bool.toNat_le (x j))
  have hbound := (Nat.le_div_iff_mul_le hs).mp hwt
  rw [Nat.mul_comm] at hbound
  by_cases hi : i ≤ n
  · rw [hzero _ (by omega), hzero i hi]
  · have hz : s * (∑ j, (x j).toNat) = 0 := by omega
    rw [hz, Nat.add_zero]

/-- A deterministic polynomial is a distribution with a single seed and no errors. -/
theorem Deg.toEps {p n d : ℕ} [Fact p.Prime] {ε : ℝ} {f : Bits n → Bool}
    (h : Deg d (fun x => ((f x).toNat : ZMod p))) (hε : 0 ≤ ε) : PDegreeEps p d ε f := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ x => ((f x).toNat : ZMod p),
    fun _ => h, ?_⟩
  intro x
  simpa using hε

end PHCC

end PartZeroProfile


/-! ## Dif -/
section PartDif

namespace PHCC

/-- The forward difference of a field-valued weight profile. -/
def Δ {K : Type} [AddCommGroup K] (F : ℕ → K) (t : ℕ) : K :=
  F (t+1) - F t

/-- Three distinct rows, with no requirement on the names of the inputs. -/
def ThreeRows {X Y : Type} (g : X → Y → Bool) : Prop :=
  ∃ a b c : X, g a ≠ g b ∧ g a ≠ g c ∧ g b ≠ g c

end PHCC

end PartDif


/-! ## ThreeRank -/
section PartThreeRank

/-!
# A full-column-rank restriction from three distinct gadget rows

First select two columns on which all three rows remain distinct. Each
of the two columns can be isolated by subtracting rows which agree on
the other column. Applying these differences to a linear relation on
the lifted columns reduces the number of coordinates by one and replaces
the weight profile by its forward difference.
-/

namespace PHCC
variable {X Y : Type} {g : X → Y → Bool}

theorem ThreeRows.depends (hg : ThreeRows g) : DependsOnBoth g := by
  obtain ⟨a,b,c,hab,hac,hbc⟩ := hg
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hab
  refine ⟨⟨a,b,y,hy⟩, ?_⟩
  by_contra hf
  push Not at hf
  have h₁ : g a y ≠ g c y := by
    intro he
    exact hac (funext fun z => (hf a z y).trans (he.trans (hf c y z)))
  have h₂ : g b y ≠ g c y := by
    intro he
    exact hbc (funext fun z => (hf b z y).trans (he.trans (hf c y z)))
  cases h : g c y <;> cases h' : g a y <;> cases h'' : g b y <;> simp_all

namespace ThreeRank

private def Isolates (h : Fin 3 → Bool → Bool) : Prop :=
  ∀ k, ∃ a b, h a k = true ∧ h b k = false ∧ h a (!k) = h b (!k)

private def table (a b c d e f : Bool) (i : Fin 3) (k : Bool) : Bool :=
  if i = 0 then (if k then a else b)
  else if i = 1 then (if k then c else d)
  else (if k then e else f)

private theorem corners : ∀ a b c d e f : Bool,
    (a,b) ≠ (c,d) → (a,b) ≠ (e,f) → (c,d) ≠ (e,f) →
      ∀ k, ∃ i j, table a b c d e f i k = true ∧ table a b c d e f j k = false ∧
        table a b c d e f i (!k) = table a b c d e f j (!k) := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem corners_of_three (hg : ThreeRows g) :
    ∃ (A : Fin 3 → X) (B : Bool → Y), Isolates (fun i k => g (A i) (B k)) := by
  obtain ⟨a,b,c,hab,hac,hbc⟩ := hg
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hab
  have hz : ∃ z, (g a y, g a z) ≠ (g c y, g c z) ∧ (g b y, g b z) ≠ (g c y, g c z) := by
    by_cases he : g a y = g c y
    · obtain ⟨z,hz⟩ := Function.ne_iff.mp hac
      refine ⟨z, fun h => hz (congrArg Prod.snd h), ?_⟩
      exact fun h => hy (he.trans (congrArg Prod.fst h).symm)
    · obtain ⟨z,hz⟩ := Function.ne_iff.mp hbc
      exact ⟨z, fun h => he (congrArg Prod.fst h), fun h => hz (congrArg Prod.snd h)⟩
  obtain ⟨z,hac',hbc'⟩ := hz
  let A := fun i : Fin 3 => if i = 0 then a else if i = 1 then b else c
  let B := fun k : Bool => if k then y else z
  have he : (fun i k => g (A i) (B k)) =
      table (g a y) (g a z) (g b y) (g b z) (g c y) (g c z) := by
    funext i k
    unfold A B table
    split <;> split <;> try rfl
    all_goals split <;> rfl
  refine ⟨A, B, ?_⟩
  rw [he]
  exact corners _ _ _ _ _ _ (fun h => hy (congrArg Prod.fst h)) hac' hbc'

variable {K : Type} [Field K] {j : ℕ} {h : Fin 3 → Bool → Bool}
private abbrev cons {α : Type} (a : α) (w : Fin j → α) :=
  Fin.cons (α := fun _ => α) a w

private def block (h : Fin 3 → Bool → Bool) (F : ℕ → K) (t : ℕ)
    (c : Bits (j+1) → K) (x : Fin j → Fin 3) (k b : Bool) : K :=
  ∑ y : Bits j, c (cons k y) * F (t + gadgetWeight h x y + b.toNat)

private theorem split_relation (F : ℕ → K) (t : ℕ) (c : Bits (j+1) → K)
    (hc : ∀ x, (∑ y, c y * F (t + gadgetWeight h x y)) = 0)
    (x : Fin j → Fin 3) (a : Fin 3) :
    block h F t c x true (h a true) + block h F t c x false (h a false) = 0 := by
  have hs := hc (cons a x)
  rw [← (Fin.consEquiv (n := j) (fun _ => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool] at hs
  have he (b : Bool) (y : Bits j) :
      t + gadgetWeight h (cons a x) (cons b y) =
      t + gadgetWeight h x y + (h a b).toNat := by
    unfold gadgetWeight
    rw [Fin.sum_univ_succ]
    simp only [cons, Fin.cons_zero, Fin.cons_succ]
    omega
  change (∑ y : Bits j, c (cons true y) *
    F (t + gadgetWeight h (cons a x) (cons true y))) +
    (∑ y : Bits j, c (cons false y) *
    F (t + gadgetWeight h (cons a x) (cons false y))) = 0 at hs
  simp_rw [he] at hs
  exact hs

private theorem difference_relation (hi : Isolates h)
    (F : ℕ → K) (t : ℕ) (c : Bits (j+1) → K)
    (hc : ∀ x, (∑ y, c y * F (t + gadgetWeight h x y)) = 0)
    (k : Bool) (x : Fin j → Fin 3) :
    (∑ y : Bits j, c (cons k y) * Δ F (t + gadgetWeight h x y)) = 0 := by
  obtain ⟨a,b,ha,hb,he⟩ := hi k
  have hsum := (split_relation F t c hc x a).trans (split_relation F t c hc x b).symm
  have hsame : block h F t c x k true = block h F t c x k false := by
    cases k
    · change h a true = h b true at he
      rw [ha,hb,he] at hsum
      exact add_left_cancel hsum
    · change h a false = h b false at he
      rw [ha,hb,he] at hsum
      exact add_right_cancel hsum
  simpa only [block, Bool.toNat_true, Bool.toNat_false, add_zero,
    Δ, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hsame

private theorem independent (hi : Isolates h) (F : ℕ → K) (t : ℕ)
    (hd : (Δ^[j] F) t ≠ 0) (c : Bits j → K)
    (hc : ∀ x, (∑ y, c y * F (t + gadgetWeight h x y)) = 0) :
    ∀ y, c y = 0 := by
  induction j generalizing F with
  | zero =>
    intro y
    have hz := hc (fun i => Fin.elim0 i)
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (by
      intro z _ hne
      exact (hne (Subsingleton.elim _ _)).elim)] at hz
    simp only [gadgetWeight, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right hd
  | succ j ih =>
    intro y
    obtain ⟨⟨k,y'⟩,rfl⟩ := (Fin.consEquiv (n := j) (fun _ => Bool)).surjective y
    rw [Function.iterate_succ_apply] at hd
    exact ih (Δ F) hd (fun y => c (cons k y)) (difference_relation hi F t c hc k) y'

end ThreeRank

/-- A nonzero j-th difference forces full column rank on a restriction
of size 3^j by 2^j, over the prime field. -/
theorem three_rank (hg : ThreeRows g) (F : ℕ → Bool) {p j t : ℕ} [Fact p.Prime]
    (h : (Δ^[j] (fun i => ((F i).toNat : ZMod p))) t ≠ 0) :
    ∃ (A : Fin 3 → X) (B : Bool → Y), 2^j ≤
      (Matrix.of fun (x : Fin j → Fin 3) (y : Bits j) =>
        ((Lift (fun a b => g (A a) (B b)) (fun w => F (t+w)) j x y).toNat : ZMod p)).rank := by
  obtain ⟨A,B,hi⟩ := ThreeRank.corners_of_three hg
  let M := Matrix.of fun (x : Fin j → Fin 3) (y : Bits j) =>
    ((Lift (fun a b => g (A a) (B b)) (fun w => F (t+w)) j x y).toNat : ZMod p)
  have hli : LinearIndependent (ZMod p) M.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    refine ThreeRank.independent hi _ t h c ?_
    intro x
    have he := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    exact he
  refine ⟨A, B, ?_⟩
  change 2^j ≤ M.rank
  rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hli]
  simp [Bits]

end PHCC

end PartThreeRank


/-! ## ThreeExact -/
section PartThreeExact

/-!
# Exact degree at small error

A nonzero difference of order r+1 gives a submatrix with 2^(r+1)
independent columns. Its 6^(r+1) entries fit inside the reciprocal
pointwise error budget, contradicting the rank cap of 2^r.
-/

namespace PHCC
open Finset

variable {X Y : Type} {n j k r p : ℕ}

/-- A restriction with fewer entries than the reciprocal error has a
single seed correct everywhere, so its exact rank meets the same bound. -/
theorem PRankAt.exact_submatrix [Fintype X] [Fintype Y] [Fact p.Prime]
    {f : X → Y → Bool} (h : PRankAt p r k f)
    {U V : Type} [Fintype U] [Fintype V] (a : U → X) (b : V → Y)
    (hsize : Fintype.card (U × V) < 2^k) :
    (Matrix.of fun u v => ((f (a u) (b v)).toNat : ZMod p)).rank ≤ 2^r := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  let err (w : Ω) (i : U × V) :=
    if P w (a i.1) (b i.2) = ((f (a i.1) (b i.2)).toNat : ZMod p) then 0 else (1:ℕ)
  have hs : (∑ w, 2^k * ∑ i, err w i) ≤ ∑ _ : Ω, Fintype.card (U × V) := by
    rw [← mul_sum, sum_comm, mul_sum]
    have hh := sum_le_sum (s := univ) (fun i : U × V => fun _ =>
      (Nat.mul_le_mul_right _ (le_max_right _ _)).trans (he (a i.1) (b i.2)))
    simpa only [err,sum_const,card_univ,smul_eq_mul,mul_comm] using hh
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty hs
  have hzero : ∑ i, err w i = 0 := by
    by_contra hne
    have hpos := Nat.le_mul_of_pos_right (2^k) (Nat.pos_of_ne_zero hne)
    exact hsize.not_ge (hpos.trans hw)
  have hmat : (P w).submatrix a b =
      Matrix.of fun u v => ((f (a u) (b v)).toNat : ZMod p) := by
    ext u v
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (err w i))).mp
      hzero (u,v) (mem_univ _)
    simpa [err] using hz
  rw [← hmat]
  exact ((P w).rank_submatrix_le a b).trans (hP w)

theorem PRankAt.swap [Fintype X] [Fintype Y] [Fact p.Prime]
    {f : X → Y → Bool} (h : PRankAt p r k f) : PRankAt p r k (Function.swap f) := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  exact ⟨Ω,hΩ,hne,fun w => (P w).transpose,fun w => by
    rw [Matrix.rank_transpose]; exact hP w, fun x y => he y x⟩

/-- Extend a short restricted gadget by t fixed ones and the remaining
fixed zeros, with the two input maps acting independently. -/
private theorem embed_three {t : ℕ} {g : X → Y → Bool}
    (hg : DependsOnBoth g) (A : Fin 3 → X) (B : Bool → Y) (ht : t+j ≤ n) :
    ∃ (a : (Fin j → Fin 3) → Fin n → X) (b : Bits j → Fin n → Y),
      ∀ x y, gadgetWeight g (a x) (b y) =
        t + gadgetWeight (fun i v => g (A i) (B v)) x y := by
  obtain ⟨x,x',y,hxy⟩ := hg.1
  have pair : ∃ u v, g u y = true ∧ g v y = false := by
    cases hx : g x y
    · exact ⟨x',x,by cases hy : g x' y <;> simp_all,hx⟩
    · exact ⟨x,x',hx,by cases hy : g x' y <;> simp_all⟩
  obtain ⟨u,v,hu,hv⟩ := pair
  let E : (Fin t ⊕ Fin j ⊕ Fin (n-(t+j))) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  refine ⟨fun z i => Sum.elim (fun _ => u) (Sum.elim (fun l => A (z l)) (fun _ => v)) (E.symm i),
          fun z i => Sum.elim (fun _ => y) (Sum.elim (fun l => B (z l)) (fun _ => y)) (E.symm i),?_⟩
  intro z w
  unfold gadgetWeight
  rw [← E.sum_comp]
  simp [Fintype.sum_sum_type,hu,hv]

private theorem three_rows_not_xor {g : X → Y → Bool} (hg : ThreeRows g) :
    ¬ IsXorGadget g := by
  obtain ⟨x,y,z,hxy,hxz,hyz⟩ := hg
  rintro ⟨a,b,hab⟩
  have he (i j : X) (h : g i ≠ g j) : a i ≠ a j := by
    intro ha
    apply h
    funext u
    rw [hab,hab,ha]
  exact (show ∀ u v w : Bool, u ≠ v → u ≠ w → v ≠ w → False from by decide)
    (a x) (a y) (a z) (he x y hxy) (he x z hxz) (he y z hyz)

theorem three_not_xor {g : X → Y → Bool}
    (hg : ThreeRows g ∨ ThreeRows (Function.swap g)) : ¬ IsXorGadget g := by
  rcases hg with hg | hg
  · exact three_rows_not_xor hg
  · rintro ⟨a,b,hab⟩
    exact three_rows_not_xor hg ⟨b,a,fun y x => (hab x y).trans (Bool.xor_comm _ _)⟩

/-- Vanishing forward differences on the available interval suffice
for exact degree. A new variable contributes itself times the first
difference of the profile on the remaining variables. -/
private theorem difference_on_set {K : Type} [CommRing K]
    (S : Finset (Fin n)) (G : ℕ → K) (r : ℕ)
    (h : ∀ t, t+(r+1) ≤ S.card → (Δ^[r+1] G) t = 0) :
    Deg r (fun x : Bits n => G (∑ i ∈ S, (x i).toNat)) := by
  induction S using Finset.induction_on generalizing r G with
  | empty => simpa using Deg.mono (Nat.zero_le r) (Deg.const (n:=n) (G 0))
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    cases r with
    | zero =>
      have hall : ∀ t, t ≤ S.card+1 → G t = G 0 := by
        intro t
        induction t with
        | zero => intro; rfl
        | succ t ht =>
          intro hc
          exact (sub_eq_zero.mp (h t hc)).trans (ht (by omega))
      convert Deg.const (n:=n) (G 0) using 1
      funext x
      apply hall
      have hsum := sum_le_card_nsmul (insert i S) (fun j => (x j).toNat) 1
        (fun j _ => by cases x j <;> decide)
      simpa [card_insert_of_notMem hi] using hsum
    | succ r =>
      have hbase := ih G (r+1) (fun t ht => h t (by omega))
      have hdiff := ih (Δ G) r (fun t ht => by
        rw [← Function.iterate_succ_apply]
        exact h t (by omega))
      convert Deg.add hbase (Deg.mul hdiff (Deg.var i)) using 1
      funext x
      rw [sum_insert hi]
      cases x i <;> simp [Δ,Nat.add_comm 1]

theorem deg_of_differences {K : Type} [CommRing K] (G : ℕ → K)
    (h : ∀ t, t+(r+1) ≤ n → (Δ^[r+1] G) t = 0) :
    Deg r (fun x : Bits n => G (∑ i, (x i).toNat)) :=
  difference_on_set univ G r (by simpa)

private theorem size_three (hk : 3*(r+1) ≤ k) :
    Fintype.card ((Fin (r+1) → Fin 3) × Bits (r+1)) < 2^k := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show Fintype.card (Bits (r+1)) = 2^(r+1) by simp [Bits],← mul_pow]
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [Nat.pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero r)

/-- With three distinct columns we can interchange the two players. -/
theorem three_depends {g : X → Y → Bool}
    (hg : ThreeRows g ∨ ThreeRows (Function.swap g)) : DependsOnBoth g := by
  rcases hg with hg | hg
  · exact hg.depends
  obtain ⟨⟨y,y',x,h⟩,⟨z,a,b,h'⟩⟩ := hg.depends
  exact ⟨⟨a,b,z,h'⟩,⟨x,y,y',h⟩⟩

variable [Fintype X] [Fintype Y] [Fact p.Prime]
    {g : X → Y → Bool} {F : ℕ → Bool}

private theorem three_exact_rows
    (h : PRankAt p r k (Lift g F n)) (hg : ThreeRows g) (hk : 3*(r+1) ≤ k) :
    Deg r (fun x : Bits n => ((F (∑ i, (x i).toNat)).toNat : ZMod p)) := by
  apply deg_of_differences (fun z => ((F z).toNat : ZMod p))
  intro t ht
  by_contra hne
  obtain ⟨A,B,hAB⟩ := three_rank hg F (p:=p) (j:=r+1) (t:=t) hne
  obtain ⟨a,b,hab⟩ := embed_three hg.depends A B ht
  have hval (x : Fin (r+1) → Fin 3) (y : Bits (r+1)) :
      Lift g F n (a x) (b y) =
      Lift (fun i v => g (A i) (B v)) (fun w => F (t+w)) (r+1) x y := by
    rw [Lift, hab]; rfl
  have hub := h.exact_submatrix a b (size_three hk)
  simp only [hval] at hub
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self r)).not_ge
    (hAB.trans hub)

/-- If the error exponent is at least three times r+1,
a three-row or three-column gadget forces low exact degree already.
Indeed 6^(r+1) entries can all be made correct by a single seed. -/
theorem PRankAt.three_exact (h : PRankAt p r k (Lift g F n))
    (hg : ThreeRows g ∨ ThreeRows (Function.swap g)) (hk : 3*(r+1) ≤ k) :
    Deg r (fun x : Bits n => ((F (∑ i, (x i).toNat)).toNat : ZMod p)) := by
  rcases hg with hg | hg
  · exact three_exact_rows h hg hk
  · exact three_exact_rows (g:=Function.swap g) (F:=F) h.swap hg hk

end PHCC

end PartThreeExact


/-! ## DegreeLift -/
section PartDegreeLift

/-! Finite quantitative lifting. The binary precision k is rounded down
on input. The degree witness gains one extra bit so that the final error
does not exceed the original error. All constants are uniform over finite
alphabets, gadgets, lengths, profiles, ranks and error parameters. -/

namespace PHCC

/-- Each of the s weight profiles is on its own Boolean cube. -/
def weightSlice (F : ℕ → Bool) (n s i : ℕ) (x : Bits ((n-i)/s)) : Bool :=
  F (i+s*(∑ j, (x j).toNat))

private theorem tail_scale (Z k : ℕ) :
    Nat.sqrt (5*(Z^2*k)*k) ≤ 3*(Z*k) := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  have h := Nat.sqrt_le (5*(Z^2*k)*k)
  rw [sq]
  exact h.trans (by nlinarith [Nat.zero_le ((Z*k)^2)])

/-- Dyadic quantitative lifting with constant depending only on p. -/
theorem dyadic_lifting (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {g : X → Y → Bool} {F : ℕ → Bool} {n s r k : ℕ},
      DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      1 ≤ k → PRankAt p r k (Lift g F n) →
      ∀ i, i < s → PDegreeAt p (C*(r+k)) (k+1) (weightSlice F n s i) := by
  obtain ⟨D,Z₀,L,hZ₀,hper⟩ := quantitative_period p geo
  obtain ⟨A,hA⟩ := choose_scale Z₀ L
  obtain ⟨B,hB⟩ := central_degree p
  refine ⟨B*((3+D)*A+1), ?_⟩
  intro X Y _ _ g F n s r k hg hs hx hk h i hi
  obtain ⟨Z,hz,hr,hZ⟩ := hA r k hk
  obtain ⟨a,ha,hc⟩ := hper hg hs hx hk hz hr h
  have ht : 0 < 5*(Z^2*k) := by have : 0 < Z := by omega
                                positivity
  have hd := hB _ _ k _ _ hk (hc.stride hi (by omega) ht)
  apply hd.mono _ le_rfl
  rw [mul_assoc B]
  apply Nat.mul_le_mul_left
  have le := Nat.mul_le_mul_left (3+D) hZ
  rw [add_mul] at le
  rw [add_mul,one_mul,mul_assoc (3+D)]
  have := tail_scale Z k
  omega

private theorem rank_log_lower {b : ℕ} (h : b ≠ 0) :
    1 ≤ Real.logb 2 (1+(b:ℝ)) := by
  apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
  rw [Real.rpow_one]
  have : (1:ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero h
  linarith

/-- Real accuracy and finite uniform rank witnesses. -/
theorem finite_lifting (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {g : X → Y → Bool} {F : ℕ → Bool} {n s b : ℕ} {ε : ℝ},
      DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      0 < ε → ε ≤ 1/3 → PRankEps p b ε (Lift g F n) →
      ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (1+(b:ℝ)) + Real.logb 2 (1/ε)) ∧
        ∀ i, i < s → PDegreeEps p d ε (weightSlice F n s i) := by
  obtain ⟨C,hC⟩ := dyadic_lifting p geo
  refine ⟨2*(C:ℝ)+1,by positivity,?_⟩
  intro X Y _ _ g F n s b ε hg hs hx he he' h
  obtain ⟨r,k,h,hk,hε,hr',hk'⟩ := h.dyadic he he'
  refine ⟨C*(r+k), ?_, fun i hi => (hC hg hs hx hk h i hi).of_dyadic hε⟩
  push_cast
  have hnn := Nat.cast_nonneg (α := ℝ) r
  have hkn := Nat.cast_nonneg (α := ℝ) k
  nlinarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α:=ℝ) C),
    mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℝ) C),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (hkn.trans hk')]

/-- Constant error, including the zero-rank case. -/
theorem finite_lifting_third (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {g : X → Y → Bool} {F : ℕ → Bool} {n s b : ℕ},
      DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      PRankEps p b (1/3) (Lift g F n) →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (1+(b:ℝ)) ∧
        ∀ i, i < s → PDegreeEps p d (1/3) (weightSlice F n s i) := by
  obtain ⟨C,hC⟩ := dyadic_lifting p geo
  refine ⟨3*(C:ℝ)+1, by positivity, ?_⟩
  intro X Y _ _ g F n s b hg hs hx h
  by_cases hb : b = 0
  · subst b
    refine ⟨0,by simp,fun i _ => ?_⟩
    exact (zero_profile p hg (h.zero le_rfl) i s (by omega)).toEps (by norm_num)
  obtain ⟨r,h,hr⟩ := h.third
  refine ⟨C*(r+1),?_,fun i hi => (hC hg hs hx (by decide) h i hi).of_dyadic (by norm_num)⟩
  push_cast
  have hl := rank_log_lower hb
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hr hl) (Nat.cast_nonneg (α:=ℝ) C)]

/-- With three rows or columns the log-error term can be dropped at
every accuracy. For sufficiently small errors exact degree suffices. -/
theorem finite_lifting_three (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {g : X → Y → Bool} {F : ℕ → Bool} {n b : ℕ} {ε : ℝ},
      (ThreeRows g ∨ ThreeRows (Function.swap g)) →
      0 < ε → ε ≤ 1/3 → PRankEps p b ε (Lift g F n) →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (1+(b:ℝ)) ∧
        PDegreeEps p d ε (fun x : Bits n => F (∑ i, (x i).toNat)) := by
  obtain ⟨C,hC⟩ := dyadic_lifting p geo
  refine ⟨11*(C:ℝ)+2,by positivity,?_⟩
  intro X Y _ _ g F n b ε hg he he' h
  have hd := three_depends hg
  by_cases hb : b = 0
  · subst b
    refine ⟨0,by simp,?_⟩
    have hz := zero_profile p hd (h.zero he') 0 1 (by decide)
    rw [show (n-0)/1 = n by omega] at hz
    simp only [one_mul, zero_add] at hz
    exact hz.toEps he.le
  obtain ⟨r,k,h,hk,hε,hr,_⟩ := h.dyadic he he'
  have hl := rank_log_lower hb
  have hnn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (show 0 ≤ Real.logb 2 (1+(b:ℝ)) by linarith)
  by_cases ht : 3*(r+1) ≤ k
  · exact ⟨r,by nlinarith,(h.three_exact hg ht).toEps he.le⟩
  have hx : 1 = 2 ↔ IsXorGadget g := iff_of_false (by decide) (three_not_xor hg)
  have hv := hC hd (.inl rfl) hx hk h 0 (by decide)
  unfold weightSlice at hv
  rw [show (n-0)/1 = n by omega] at hv
  simp only [one_mul,zero_add] at hv
  refine ⟨C*(r+k),?_,hv.of_dyadic hε⟩
  push_cast
  have ht' : (k:ℝ) ≤ 3*(r+1:ℝ) := by exact_mod_cast (le_of_not_ge ht)
  have hsum : (r:ℝ)+k ≤ 11 * Real.logb 2 (1+(b:ℝ)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℝ) C)]

end PHCC

end PartDegreeLift


/-! ## WeightedRank -/
section PartWeightedRank

/-!
# Arbitrary real distributions for probabilistic rank

A majority of three independent samples reduces the error to at most 7ε/9.
Rounding the resulting weights down to integer multiplicities then loses
less mass than this margin allows. The resulting uniform distribution
works at the original error parameter, including equality at ε = 1/3.
-/

namespace PHCC
open Finset

/-- Probabilistic rank with arbitrary real weights. The set of all matrices
of a fixed finite shape over the prime field is finite. -/
def RandomRank {X Y : Type} [Fintype X] [Fintype Y] (p : ℕ) [Fact p.Prime]
    (b : ℕ) (ε : ℝ) (f : X → Y → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Matrix X Y (ZMod p)) (w : Ω → ℝ),
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧ (∀ a, (P a).rank ≤ b) ∧
    ∀ x y, (∑ a, if P a x y = ((f x y).toNat : ZMod p) then 0 else w a) ≤ ε

namespace RandomRank

variable {X Y K Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω]
    [Field K] [DecidableEq K] {p b : ℕ} [Fact p.Prime] {ε : ℝ} {f : X → Y → Bool}

private def bad (c : Bool) (x : K) (w : ℝ) := if x = (c.toNat : K) then 0 else w

/-- Count each triple with two or more errors once, including triples where
all three values are wrong. -/
private theorem pointwise (c : Bool) (x y z : K) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    bad c (maj3 x y z) (a*b*d) ≤
      bad c x a * bad c y b * d + bad c x a * b * bad c z d +
        a * bad c y b * bad c z d - 2 * bad c x a * bad c y b * bad c z d := by
  have hxy (t : K) : maj3 (c.toNat:K) (c.toNat:K) t = c.toNat := by
    cases c <;> simp [maj3]; ring
  have hxz : maj3 (c.toNat:K) y (c.toNat:K) = c.toNat := by
    cases c <;> simp [maj3]; ring
  have hyz : maj3 x (c.toNat:K) (c.toNat:K) = c.toNat := by
    cases c <;> simp [maj3]; ring
  have hw : 0 ≤ a*b*d := mul_nonneg (mul_nonneg ha hb) hd
  unfold bad
  by_cases hx : x = (c.toNat:K) <;> by_cases hy : y = (c.toNat:K) <;>
    by_cases hz : z = (c.toNat:K) <;> simp [hx,hy,hz,hxy,hxz,hyz] <;>
    split <;> linarith only [hw]

private def tripleWeight (w : Ω → ℝ) (a : Ω × Ω × Ω) :=
  w a.1 * w a.2.1 * w a.2.2

private theorem contract (c : Bool) (P : Ω → K) (w : Ω → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : (∑ a, w a) = 1)
    (h : (∑ a, bad c (P a) (w a)) ≤ ε) (he : ε ≤ 1/3) :
    (∑ a : Ω × Ω × Ω, bad c (maj3 (P a.1) (P a.2.1) (P a.2.2))
      (tripleWeight w a)) ≤ 7/9*ε := by
  refine (sum_le_sum (fun a _ => pointwise c (P a.1) (P a.2.1) (P a.2.2)
    (hw a.1) (hw a.2.1) (hw a.2.2))).trans ?_
  simp only [Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← sum_mul, hs, one_mul, mul_one]
  let E := ∑ a, bad c (P a) (w a)
  have h₀ : 0 ≤ E := sum_nonneg fun a _ => by unfold bad; split; exact le_rfl; exact hw _
  have h₁ : 0 ≤ 1 - 3*E := by unfold E; linarith
  have h₂ : 0 ≤ 7 - 6*E := by unfold E; linarith
  have h₃ := mul_nonneg h₀ (mul_nonneg h₁ h₂)
  unfold E at h₃
  nlinarith only [h₃,h]

omit [DecidableEq K] in
private theorem rank_three (A B C : Matrix X Y K) (hA : A.rank ≤ b)
    (hB : B.rank ≤ b) (hC : C.rank ≤ b) :
    Matrix.rank (Matrix.of fun x y => maj3 (A x y) (B x y) (C x y)) ≤ 4*b^3 := by
  by_cases hb : b = 0
  · subst b
    have hz (D : Matrix X Y K) (hd : D.rank ≤ 0) (x : X) (y : Y) : D x y = 0 := by
      obtain ⟨u,v,h⟩ := rk_decompose D
      rw [h]
      exact sum_eq_zero fun i _ => False.elim (Nat.not_lt_zero i.val (i.isLt.trans_le hd))
    have he : (Matrix.of fun x y => maj3 (A x y) (B x y) (C x y)) = 0 := by
      ext x y
      simp [hz A hA, hz B hB, hz C hC, maj3]
    rw [he, Matrix.rank_zero]; exact Nat.zero_le _
  · exact rank_maj3 A B C b (by omega) hA hB hC

private theorem boost (h : RandomRank p b ε f) (he : ε ≤ 1/3) :
    RandomRank p (4*b^3) (7/9*ε) f := by
  obtain ⟨Ω,hΩ,P,w,hw,hs,hr,he'⟩ := h
  let Q := fun a : Ω × Ω × Ω => Matrix.of fun x y =>
    maj3 (P a.1 x y) (P a.2.1 x y) (P a.2.2 x y)
  refine ⟨Ω × Ω × Ω, inferInstance, Q, tripleWeight w, ?_, ?_, ?_, ?_⟩
  · exact fun a => mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)
  · simp only [tripleWeight, Fintype.sum_prod_type, ← mul_sum, hs, mul_one]
  · exact fun a => rank_three _ _ _ (hr a.1) (hr a.2.1) (hr a.2.2)
  · exact fun x y => contract (f x y) (fun a => P a x y) w hw hs (he' x y) he

/-- Replace a sample of weight w by floor(Nw) copies. At most one copy
per original outcome is lost, and no error count is rounded upwards. -/
private theorem round_down (h : RandomRank p b (7/9*ε) f) (he : 0 < ε) :
    PRankEps p b ε f := by
  obtain ⟨Ω,hΩ,P,w,hw,hs,hr,herr⟩ := h
  let N := 9*((Fintype.card Ω:ℝ)+1)
  have hN : 0 < N := by unfold N; positivity
  let copies := fun a => ⌊N*w a⌋₊
  let S := Σ a : Ω, Fin (copies a)
  have hmass : 7/9*N ≤ (Fintype.card S:ℝ) := by
    have hsum := sum_le_sum (s := univ) (fun a _ => (Nat.lt_floor_add_one (N*w a)).le)
    rw [← mul_sum, hs, mul_one, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one] at hsum
    simp only [S, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, copies]
    unfold N at *
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)]
  have hpos : 0 < (Fintype.card S:ℝ) := lt_of_lt_of_le (by positivity) hmass
  have hne : Nonempty S := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hpos)
  refine ⟨S, inferInstance, hne, fun s => P s.1, fun s => hr s.1, ?_⟩
  intro x y
  have hb (a : Ω) : ((copies a * (if P a x y = ((f x y).toNat : ZMod p)
      then 0 else 1) : ℕ) : ℝ) ≤
      N * (if P a x y = ((f x y).toNat : ZMod p) then 0 else w a) := by
    by_cases hxy : P a x y = ((f x y).toNat : ZMod p)
    · simp [hxy]
    · simp only [hxy, ite_false, Nat.mul_one]
      exact Nat.floor_le (mul_nonneg hN.le (hw a))
  have hsum := sum_le_sum (s := univ) fun a _ => hb a
  rw [← mul_sum] at hsum
  have hsigma : (∑ s : S, if P s.1 x y = ((f x y).toNat : ZMod p)
      then 0 else 1 : ℕ) = ∑ a, copies a * (if P a x y = ((f x y).toNat : ZMod p)
      then 0 else 1) := by
    unfold S
    rw [Fintype.sum_sigma]
    refine sum_congr rfl ?_
    intro a _
    change (∑ _ : Fin (copies a), if P a x y = ((f x y).toNat : ZMod p)
      then 0 else 1 : ℕ) = _
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsigma, Nat.cast_sum]
  refine hsum.trans ((mul_le_mul_of_nonneg_left (herr x y) hN.le).trans ?_)
  rw [show N * (7/9*ε) = ε * (7/9*N) by ring]
  exact mul_le_mul_of_nonneg_left hmass he.le

/-- Real seed probabilities give uniform finite-seed approximants at the
same accuracy, with a cubic rank overhead. -/
theorem uniform (h : RandomRank p b ε f) (he : 0 < ε) (he' : ε ≤ 1/3) :
    PRankEps p (4*b^3) ε f :=
  (h.boost he').round_down he

end RandomRank

/-- The cubic overhead changes log(1+rank) by at most a factor of five. -/
theorem logb_boost (b : ℕ) :
    Real.logb 2 (1+((4*b^3:ℕ):ℝ)) ≤ 5*Real.logb 2 (1+(b:ℝ)) := by
  have hb : 1 + ((4*b^3:ℕ):ℝ) ≤ (1+(b:ℝ))^5 := by
    push_cast
    linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 2,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 3,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 4,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 5,
      Nat.cast_nonneg (α := ℝ) b]
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hb
  rw [Real.logb_pow] at h
  norm_num at h ⊢
  exact h

end PHCC

end PartWeightedRank


/-! ## Multilinear -/
section PartMultilinear

/-!
# Squarefree monomials and degree on the Boolean cube

The inductive degree predicate permits arbitrary products. On Boolean
inputs each such expression can be written using only squarefree monomials,
without any increase in degree or any change in its values. This applies
separately to every seed of a probabilistic polynomial.
-/

namespace PHCC
open Finset

/-- A coefficient for each subset of input coordinates, zero above d. -/
def MultilinearAt {n : ℕ} {K : Type} [Field K] (d : ℕ) (P : Bits n → K) : Prop :=
  ∃ a : Finset (Fin n) → K, (∀ S, d < S.card → a S = 0) ∧
    ∀ x, P x = ∑ S : Finset (Fin n), a S * ∏ i ∈ S, ((x i).toNat : K)

variable {n d e : ℕ} {K : Type} [Field K] {P Q : Bits n → K}

namespace MultilinearAt

private def term (K : Type) [Field K] (S : Finset (Fin n)) (x : Bits n) : K :=
  ∏ i ∈ S, ((x i).toNat : K)

/-- Repeated variables can be discarded, since bits are idempotent. -/
private theorem term_mul (S T : Finset (Fin n)) (x : Bits n) :
    term K S x * term K T x = term K (S ∪ T) x := by
  unfold term
  rw [← prod_union_inter]
  by_cases h : ∀ i ∈ S ∩ T, x i = true
  · have hi : (∏ i ∈ S ∩ T, ((x i).toNat : K)) = 1 :=
      prod_eq_one fun i hi => by simp [h i hi]
    rw [hi, mul_one]
  · push Not at h
    obtain ⟨i, hi, hz⟩ := h
    have hu : i ∈ S ∪ T := mem_union_left _ (mem_inter.mp hi).1
    rw [prod_eq_zero hu (by simp [Bool.eq_false_iff.mpr hz]), zero_mul]

private theorem single (a : K) (S : Finset (Fin n)) (hs : S.card ≤ d) :
    MultilinearAt d (fun x => a * term K S x) := by
  refine ⟨fun T => if S = T then a else 0, ?_, ?_⟩
  · intro T ht
    have hne : S ≠ T := by intro he; subst T; omega
    simp [hne]
  · intro x
    simp [ite_mul, term]

private theorem sum {ι : Type} [Fintype ι] (f : ι → Bits n → K)
    (h : ∀ i, MultilinearAt d (f i)) :
    MultilinearAt d (fun x => ∑ i, f i x) := by
  choose a ha he using h
  refine ⟨fun S => ∑ i, a i S, fun S hS => sum_eq_zero (fun i _ => ha i S hS), ?_⟩
  intro x
  simp_rw [he, sum_mul]
  rw [sum_comm]

private theorem mul (hP : MultilinearAt d P) (hQ : MultilinearAt e Q) :
    MultilinearAt (d+e) (fun x => P x * Q x) := by
  obtain ⟨a,ha,hP⟩ := hP
  obtain ⟨b,hb,hQ⟩ := hQ
  let f := fun (S T : Finset (Fin n)) (x : Bits n) =>
    a S * term K S x * (b T * term K T x)
  have hf : ∀ S T, MultilinearAt (d+e) (f S T) := by
    intro S T
    by_cases hu : (S ∪ T).card ≤ d+e
    · convert single (a S * b T) (S ∪ T) hu using 1
      funext x
      unfold f
      rw [← term_mul]
      ring
    · have hz : a S = 0 ∨ b T = 0 := by
        have h := card_union_le S T
        by_cases hd : d < S.card
        · exact .inl (ha S hd)
        · exact .inr (hb T (by omega))
      convert single (0 : K) (∅ : Finset (Fin n)) (by simp : (∅ : Finset (Fin n)).card ≤ d+e)
        using 1
      funext x
      rcases hz with h|h <;> simp [f,h]
  convert sum (fun S x => ∑ T, f S T x) (fun S => sum (f S) (hf S)) using 1
  funext x
  rw [hP, hQ, sum_mul]
  simp_rw [mul_sum]
  rfl

private theorem deg_term (S : Finset (Fin n)) : Deg S.card (term K S) := by
  unfold term
  induction S using Finset.induction_on with
  | empty => simpa using Deg.const (n := n) (1 : K)
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_comm]
    simpa only [prod_insert hi] using Deg.mul (Deg.var i) ih

theorem deg (h : MultilinearAt d P) : Deg d P := by
  obtain ⟨a,ha,he⟩ := h
  rw [funext he]
  refine Deg.sum (fun S x => a S * term K S x) ?_
  intro S
  by_cases hs : S.card ≤ d
  · exact Deg.mono (by omega : 0 + S.card ≤ d) (Deg.mul (Deg.const (a S)) (deg_term S))
  · simpa [ha S (by omega)] using Deg.mono (Nat.zero_le d) (Deg.const (n := n) (0 : K))

end MultilinearAt

/-- Multilinearization preserves every evaluation, including evaluations
on which a probabilistic approximation makes an error. -/
theorem Deg.multilinear (h : Deg d P) : MultilinearAt d P := by
  induction h with
  | const c =>
    simpa [MultilinearAt.term] using
      MultilinearAt.single c (∅ : Finset (Fin n)) (by simp : (∅ : Finset (Fin n)).card ≤ 0)
  | var i =>
    simpa [MultilinearAt.term] using
      MultilinearAt.single (1 : K) {i} (by simp : ({i} : Finset (Fin n)).card ≤ 1)
  | add _ _ hP hQ =>
    obtain ⟨a,ha,hP⟩ := hP
    obtain ⟨b,hb,hQ⟩ := hQ
    refine ⟨fun S => a S + b S, fun S hs => by simp [ha S hs, hb S hs], ?_⟩
    intro x
    simp only [hP, hQ, add_mul, sum_add_distrib]
  | mul _ _ hP hQ => exact MultilinearAt.mul hP hQ
  | mono hde _ hP =>
    obtain ⟨a,ha,hP⟩ := hP
    exact ⟨a, fun S hs => ha S (hde.trans_lt hs), hP⟩

theorem deg_iff_multilinear : Deg d P ↔ MultilinearAt d P :=
  ⟨Deg.multilinear, MultilinearAt.deg⟩

variable {p : ℕ} [Fact p.Prime] {ε : ℝ} {f : Bits n → Bool}

theorem PDegreeEps.multilinear (h : PDegreeEps p d ε f) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, MultilinearAt d (P w)) ∧ ∀ x,
        ((∑ w, if P w x = ((f x).toNat : ZMod p) then 0 else 1 : ℕ) : ℝ)
          ≤ ε * Fintype.card Ω := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  exact ⟨Ω,hΩ,hne,P, fun w => (hP w).multilinear, he⟩

theorem pdegree_eps_iff_multilinear : PDegreeEps p d ε f ↔
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, MultilinearAt d (P w)) ∧ ∀ x,
        ((∑ w, if P w x = ((f x).toNat : ZMod p) then 0 else 1 : ℕ) : ℝ)
          ≤ ε * Fintype.card Ω := by
  refine ⟨PDegreeEps.multilinear, ?_⟩
  rintro ⟨Ω,hΩ,hne,P,hP,he⟩
  exact ⟨Ω,hΩ,hne,P,fun w => (hP w).deg,he⟩

end PHCC

end PartMultilinear


/-! ## Measures -/
section PartMeasures

/-!
# Numerical probabilistic rank and probabilistic degree

For each nonnegative error parameter the sets of achievable budgets are
nonempty. A deterministic exact matrix or an exact truth-table polynomial
supplies a witness, so the natural-number infima are attained.
-/

namespace PHCC

open Finset

/-- Minimum rank among all real-weighted pointwise approximants. -/
noncomputable def probabilisticRank {X Y : Type} [Fintype X] [Fintype Y]
    (p : ℕ) [Fact p.Prime] (ε : ℝ) (f : X → Y → Bool) : ℕ :=
  sInf {b | RandomRank p b ε f}

/-- Real-weighted distribution on multilinear polynomials of degree at most d.
Evaluations are over the prime field and errors are measured pointwise. -/
def RandomDegree (p : ℕ) [Fact p.Prime] {n : ℕ} (d : ℕ) (ε : ℝ) (f : Bits n → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Bits n → ZMod p) (w : Ω → ℝ),
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧ (∀ a, MultilinearAt d (P a)) ∧
    ∀ x, (∑ a, if P a x = ((f x).toNat : ZMod p) then 0 else w a) ≤ ε

/-- Minimum multilinear degree among all real-weighted approximants. -/
noncomputable def probabilisticDegree (p : ℕ) [Fact p.Prime] {n : ℕ} (ε : ℝ)
    (f : Bits n → Bool) : ℕ :=
  sInf {d | RandomDegree p d ε f}

variable {X Y : Type} [Fintype X] [Fintype Y] {n b p d : ℕ} [Fact p.Prime] {ε : ℝ}

theorem RandomRank.bound {f : X → Y → Bool} (h : RandomRank p b ε f) :
    probabilisticRank p ε f ≤ b :=
  Nat.sInf_le (s := {r | RandomRank p r ε f}) h

theorem rank_witness (p : ℕ) [Fact p.Prime] {ε : ℝ} (he : 0 ≤ ε) (f : X → Y → Bool) :
    RandomRank p (probabilisticRank p ε f) ε f := by
  apply Nat.sInf_mem (s := {b | RandomRank p b ε f})
  let M := Matrix.of fun x y => ((f x y).toNat : ZMod p)
  refine ⟨M.rank, Unit, inferInstance, fun _ => M, fun _ => 1, fun _ => zero_le_one,
    by simp, fun _ => le_rfl, ?_⟩
  intro x y
  simpa [M] using he

namespace Measures

variable {K : Type} [Field K]

/-- Each literal is a coordinate or its complement. -/
private theorem literal (i : Fin n) (z : Bool) :
    Deg 1 (fun x : Bits n => if x i = z then (1:K) else 0) := by
  cases z
  · convert (Deg.var (K := K) i).complement using 1
    funext x
    cases h : x i <;> simp [h]
  · convert Deg.var (K := K) i using 1
    funext x
    cases x i <;> simp

/-- The product of the n matching literals is the indicator of one point. -/
private theorem point (z : Bits n) :
    Deg n (fun x : Bits n => if x = z then (1:K) else 0) := by
  have product (s : Finset (Fin n)) :
      Deg s.card (fun x : Bits n => ∏ i ∈ s, if x i = z i then (1:K) else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using Deg.const (n := n) (1:K)
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi, Nat.add_comm]
      simpa only [prod_insert hi] using Deg.mul (literal i (z i)) ih
  have hall := product univ
  rw [card_univ, Fintype.card_fin] at hall
  convert hall using 1
  funext x
  by_cases h : x = z
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, prod_eq_zero (mem_univ i) (ite_eq_right hi)]

/-- Interpolate any function by a sum of weighted point indicators. -/
theorem exact_polynomial (f : Bits n → K) : MultilinearAt n f := by
  let term := fun (z x : Bits n) => f z * (if x = z then 1 else 0)
  have ht (z : Bits n) : Deg n (term z) := by
    simpa only [zero_add, term] using (Deg.const (f z)).mul (point z)
  apply Deg.multilinear
  convert Deg.sum term ht using 1
  funext x
  rw [Fintype.sum_eq_single x]
  · simp [term]
  · intro z hz
    simp [term, Ne.symm hz]

end Measures

theorem RandomDegree.bound {f : Bits n → Bool} (h : RandomDegree p d ε f) :
    probabilisticDegree p ε f ≤ d :=
  Nat.sInf_le (s := {e | RandomDegree p e ε f}) h

theorem RandomDegree.full (p : ℕ) [Fact p.Prime] {ε : ℝ} (he : 0 ≤ ε) (f : Bits n → Bool) :
    RandomDegree p n ε f := by
  refine ⟨Unit, inferInstance, fun _ x => ((f x).toNat : ZMod p), fun _ => 1,
    fun _ => zero_le_one, by simp, fun _ => Measures.exact_polynomial _, ?_⟩
  intro x
  simpa using he

theorem degree_witness (p : ℕ) [Fact p.Prime] {ε : ℝ} (he : 0 ≤ ε) (f : Bits n → Bool) :
    RandomDegree p (probabilisticDegree p ε f) ε f :=
  Nat.sInf_mem (s := {d | RandomDegree p d ε f}) ⟨n, RandomDegree.full p he f⟩

/-- A uniform seed is an instance of a real-weighted distribution. -/
theorem PDegreeEps.weighted {f : Bits n → Bool} (h : PDegreeEps p d ε f) :
    RandomDegree p d ε f := by
  obtain ⟨Ω,hΩ,hne,P,hP,herr⟩ := h.multilinear
  have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine ⟨Ω,hΩ,P,fun _ => 1/(Fintype.card Ω:ℝ),fun _ => by positivity,?_,hP,?_⟩
  · simp [hc.ne']
  intro x
  have he := (div_le_iff₀ hc).mpr (herr x)
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Finset.sum_div,
    ite_div, zero_div] at he
  exact he

theorem PDegreeEps.bound {f : Bits n → Bool} (h : PDegreeEps p d ε f) :
    probabilisticDegree p ε f ≤ d :=
  h.weighted.bound

end PHCC

end PartMeasures


/-! ## Quantitative -/
section PartQuantitative

/-! Numerical forms of the quantitative lifting theorems.
Both minima are over real probability weights. The estimated rank can
come from completely nonsymmetric matrices with arbitrary field values
at error positions. -/
namespace PHCC

/-- The maximum over the s strided profiles. For s = 1 this is just
probabilistic degree. For s = 2 it separates the even and odd layers. -/
noncomputable def profileDegree (p : ℕ) [Fact p.Prime] (ε : ℝ) (F : ℕ → Bool) (n s : ℕ) : ℕ :=
  Finset.univ.sup (fun i : Fin s => probabilisticDegree p ε (weightSlice F n s i.val))

private theorem profile_le {p n s d : ℕ} [Fact p.Prime] {ε : ℝ} {F : ℕ → Bool}
    (h : ∀ i, i < s → PDegreeEps p d ε (weightSlice F n s i)) :
    profileDegree p ε F n s ≤ d :=
  Finset.sup_le (fun i _ => (h i.val i.isLt).bound)

theorem profileDegree_one (p : ℕ) [Fact p.Prime] (ε : ℝ) (F : ℕ → Bool) (n : ℕ) :
    profileDegree p ε F n 1 =
      probabilisticDegree p ε (fun z : Bits n => F (∑ i, (z i).toNat)) := by
  have h : profileDegree p ε F n 1 = probabilisticDegree p ε (weightSlice F n 1 0) := by
    unfold profileDegree
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      rw [show i.val = 0 by omega]
    · exact Finset.le_sup (f := fun i : Fin 1 => probabilisticDegree p ε
        (weightSlice F n 1 i.val)) (Finset.mem_univ (0:Fin 1))
  rw [h]
  unfold weightSlice
  rw [show (n-0)/1 = n by omega]
  simp only [one_mul,zero_add]

/-- Variable error. A single constant works for all gadgets, profiles,
input lengths and errors in the stated range. -/
theorem quantitative_lifting (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] {g : X → Y → Bool}
      {s : ℕ}, DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      ∀ (F : ℕ → Bool) (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1/3 →
        (profileDegree p ε F n s : ℝ) ≤ C *
          (Real.logb 2 (1+(probabilisticRank p ε (Lift g F n):ℝ)) + Real.logb 2 (1/ε)) := by
  obtain ⟨C,hC,h⟩ := finite_lifting p geo
  refine ⟨C*5,by positivity,?_⟩
  intro X Y _ _ g s hg hs hx F n ε he he'
  let b := probabilisticRank p ε (Lift g F n)
  obtain ⟨d,hd,hd'⟩ := h hg hs hx he he'
    ((rank_witness p he.le (Lift g F n)).uniform he he')
  have hlog : 0 ≤ Real.logb 2 (1/ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div he).mpr (by linarith))
  have hpd : (profileDegree p ε F n s : ℝ) ≤ d := by exact_mod_cast profile_le hd'
  apply (hpd.trans hd).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hq := logb_boost b
  unfold b at hq
  linarith

/-- At error one third, the additive log inverse error disappears. -/
theorem quantitative_lifting_third (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] {g : X → Y → Bool}
      {s : ℕ}, DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      ∀ (F : ℕ → Bool) (n : ℕ), (profileDegree p (1/3) F n s : ℝ) ≤
        C * Real.logb 2 (1+(probabilisticRank p (1/3) (Lift g F n):ℝ)) := by
  obtain ⟨C,hC,h⟩ := finite_lifting_third p geo
  refine ⟨C*5,by positivity,?_⟩
  intro X Y _ _ g s hg hs hx F n
  have hw := rank_witness p (by norm_num : (0:ℝ) ≤ 1/3) (Lift g F n)
  obtain ⟨d,hd,hd'⟩ := h hg hs hx (hw.uniform (by norm_num) le_rfl)
  have hpd : (profileDegree p (1/3) F n s : ℝ) ≤ d := by exact_mod_cast profile_le hd'
  apply (hpd.trans hd).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (logb_boost _) hC.le

/-- Three distinct rows or columns remove the log-error term at every accuracy. -/
theorem quantitative_lifting_three (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] {g : X → Y → Bool},
      (ThreeRows g ∨ ThreeRows (Function.swap g)) →
      ∀ (F : ℕ → Bool) (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1/3 →
        (probabilisticDegree p ε (fun z : Bits n => F (∑ i, (z i).toNat)) : ℝ) ≤
        C * Real.logb 2 (1+(probabilisticRank p ε (Lift g F n):ℝ)) := by
  obtain ⟨C,hC,h⟩ := finite_lifting_three p geo
  refine ⟨C*5,by positivity,?_⟩
  intro X Y _ _ g hg F n ε he he'
  obtain ⟨d,hd,hd'⟩ := h hg he he'
    ((rank_witness p he.le (Lift g F n)).uniform he he')
  have hpd : (probabilisticDegree p ε (fun z : Bits n => F (∑ i, (z i).toNat)) : ℝ) ≤ d :=
    by exact_mod_cast hd'.bound
  apply (hpd.trans hd).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (logb_boost _) hC.le

/-- Theorem 1. Probabilistic degree lifting for intersection. -/
theorem intersection_lifting (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℕ → Bool) (n : ℕ),
      (probabilisticDegree p (1/3) (fun z : Bits n => F (∑ i, (z i).toNat)) : ℝ) ≤
      C * Real.logb 2 (1+(probabilisticRank p (1/3)
        (fun x y : Bits n => F (bitOverlap x y)):ℝ)) := by
  obtain ⟨C,hC,h⟩ := quantitative_lifting_third p geo
  refine ⟨C,hC,fun F n => ?_⟩
  rw [←profileDegree_one]
  exact h and_dep (.inl rfl) and_type F n

end PHCC

end PartQuantitative
