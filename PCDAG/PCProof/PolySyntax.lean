import PCProof.Basic
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Translation to syntactic polynomial calculus

The lifted proof uses subcube lines and span membership on functions. Here we
expand its rules into ordinary multiplication by variables, addition and scaling,
with actual polynomials and a degree bound on every intermediate line. No
Boolean reductions or Boolean axioms are needed.
-/
namespace PCL
noncomputable section
open Finset MvPolynomial
open scoped Classical

variable {I Z : Type} [DecidableEq I] {K : Type} [Field K]

/-- Literal product for a subcube. -/
def boxPoly (K : Type) [Field K] (S : Finset I) (v : I → Bool) : MvPolynomial I K :=
  ∏ i ∈ S, if v i then X i else (1 - X i)

omit [DecidableEq I] in
theorem boxPoly_congr {S : Finset I} {v w : I → Bool}
    (h : ∀ i ∈ S, v i = w i) : boxPoly K S v = boxPoly K S w := by
  unfold boxPoly
  apply prod_congr rfl
  intro i hi
  rw [h i hi]

theorem boxPoly_insert (K : Type) [Field K] {i : I} {S : Finset I} (v : I → Bool)
    (hi : i ∉ S) : boxPoly K (insert i S) v =
    (if v i then X i else 1 - X i) * boxPoly K S v := by
  unfold boxPoly
  rw [prod_insert hi]

omit [DecidableEq I] in
theorem degree_boxPoly (S : Finset I) (v : I → Bool) :
    (boxPoly K S v).totalDegree ≤ S.card := by
  unfold boxPoly
  refine (totalDegree_finset_prod _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      split
      · exact (totalDegree_X _).le
      · have h : (1 - X i : MvPolynomial I K) = 1 + (-1 : K) • X i := by
          rw [neg_one_smul, sub_eq_add_neg]
        rw [h]
        apply (totalDegree_add _ _).trans
        refine max_le (by simp) ?_
        exact (totalDegree_smul_le _ _).trans (totalDegree_X _).le
    _ = _ := by simp

/-- Standard PC over the literal-product axioms for all valid subcubes. -/
inductive PolynomialCalculus (K : Type) [Field K] {I Z : Type}
    (R : (I → Bool) → Z → Prop) (D : ℕ) : MvPolynomial I K → Prop where
  | zero : PolynomialCalculus K R D 0
  | axiomLine {S : Finset I} {v : I → Bool} (size : S.card ≤ D)
      (valid : ∃ a, ∀ z : I → Bool, (∀ i ∈ S, z i = v i) → R z a) :
      PolynomialCalculus K R D (boxPoly K S v)
  | add {p q} (hp : PolynomialCalculus K R D p)
      (hq : PolynomialCalculus K R D q) : PolynomialCalculus K R D (p + q)
  | scale {p} (a : K) (hp : PolynomialCalculus K R D p) :
      PolynomialCalculus K R D (a • p)
  | mulX {p} (i : I) (hp : PolynomialCalculus K R D p) (degree : p.totalDegree < D) :
      PolynomialCalculus K R D (X i * p)

variable {R : (I → Bool) → Z → Prop} {D : ℕ}

omit [DecidableEq I] in
theorem PolynomialCalculus.degree {p : MvPolynomial I K} (hp : PolynomialCalculus K R D p) :
    p.totalDegree ≤ D := by
  induction hp with
  | zero => simp
  | axiomLine size _ => exact (degree_boxPoly _ _).trans size
  | add _ _ ih jh => exact (totalDegree_add _ _).trans (max_le ih jh)
  | scale _ _ ih => exact (totalDegree_smul_le _ _).trans ih
  | mulX i _ degree _ =>
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X, add_comm]
    exact degree

theorem PolynomialCalculus.refineBox {S T : Finset I} {v w : I → Bool}
    (hp : PolynomialCalculus K R D (boxPoly K S v))
    (hst : S ⊆ T) (hag : ∀ i ∈ S, w i = v i) (hD : T.card ≤ D) :
    PolynomialCalculus K R D (boxPoly K T w) := by
  rw [← boxPoly_congr hag] at hp
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : S = T
    · exact he ▸ hp
    have ht : S ⊂ T := ⟨hst, fun h => he (Subset.antisymm hst h)⟩
    obtain ⟨i, hi, hs⟩ := ssubset_iff_exists_subset_erase.mp ht
    have hlt := (card_erase_lt_of_mem hi).trans_le hD
    have hline := ih (T.erase i) (erase_ssubset hi) hs hlt.le
    have hmul := hline.mulX i ((degree_boxPoly _ _).trans_lt hlt)
    conv => rhs; rw [← insert_erase hi, boxPoly_insert K w (notMem_erase i T)]
    split
    · exact hmul
    · rw [sub_mul, one_mul, sub_eq_add_neg]
      simpa only [neg_one_smul] using (hline.add (hmul.scale (-1)))

variable [Fintype I]

/-- Multilinear Boolean interpolation. -/
def interpolate (K : Type) [Field K] :
    ((I → Bool) → K) →ₗ[K] MvPolynomial I K where
  toFun f := ∑ z, f z • boxPoly K univ z
  map_add' f g := by simp [add_smul, sum_add_distrib]
  map_smul' a f := by simp [smul_sum, smul_smul]

omit [Fintype I] in
theorem cube_split (K : Type) [Field K] {S : Finset I} {i : I} (hi : i ∉ S)
    (v : I → Bool) :
    cube K S v = cube K (insert i S) (Function.update v i true) +
      cube K (insert i S) (Function.update v i false) := by
  funext z
  have h (b : Bool) :
      (∀ j ∈ insert i S, z j = Function.update v i b j) ↔
      z i = b ∧ (∀ j ∈ S, z j = v j) := by
    rw [forall_mem_insert, Function.update_self]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
  simp only [Pi.add_apply, cube, h]
  cases hx : z i <;> simp

omit [Fintype I] in
theorem poly_split (K : Type) [Field K] {S : Finset I} {i : I} (hi : i ∉ S)
    (v : I → Bool) :
    boxPoly K S v = boxPoly K (insert i S) (Function.update v i true) +
      boxPoly K (insert i S) (Function.update v i false) := by
  have h (b : Bool) : boxPoly K S (Function.update v i b) = boxPoly K S v := by
    apply boxPoly_congr
    intro j hj
    exact Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj) _ _
  rw [boxPoly_insert K _ hi, boxPoly_insert K _ hi, h, h, Function.update_self,
    Function.update_self]
  simp [sub_mul]

theorem interpolate_cube (S : Finset I) (v : I → Bool) :
    interpolate K (cube K S v) = boxPoly K S v := by
  refine Finset.strongDownwardInductionOn (n := Fintype.card I)
    (p := fun S => ∀ v, interpolate K (cube K S v) = boxPoly K S v)
    S ?_ (card_le_univ _) v
  intro S ih _ v
  by_cases hall : S = univ
  · subst S
    have he (z : I → Bool) : (∀ i ∈ univ, z i = v i) ↔ z = v := by
      simp [funext_iff]
    change (∑ z, cube K univ v z • boxPoly K univ z) = _
    simp only [cube, he, ite_smul]
    simp
  · have hs : S ⊂ univ := ⟨subset_univ _,fun h => hall (Subset.antisymm (subset_univ _) h)⟩
    obtain ⟨i, _, hi⟩ := (ssubset_iff_of_subset (subset_univ _)).mp hs
    have h := ih (card_le_univ _) (ssubset_insert hi)
    rw [cube_split K hi v, map_add, h, h, ← poly_split K hi v]

/-- A restricted cube proof expands to ordinary polynomial calculus with no increase in degree. -/
theorem PC.toPolynomialCalculus {S : Finset I} {v : I → Bool}
    (hp : PC K R D S v) : PolynomialCalculus K R D (boxPoly K S v) := by
  induction hp with
  | start size valid => exact .axiomLine size valid
  | @step S v _ L base small sub agree _ eqn ih =>
    rw [← interpolate_cube]
    refine Submodule.span_induction
      (p := fun f _ => PolynomialCalculus K R D (interpolate K f)) ?_ ?_ ?_ ?_ eqn
    · rintro _ ⟨p, hp, rfl⟩
      rw [interpolate_cube]
      exact (ih p hp).refineBox (sub p hp) (agree p hp) (small p hp)
    · dsimp only
      rw [map_zero]
      exact .zero
    · intro f g _ _ hf hg
      rw [map_add]
      exact hf.add hg
    · intro a f _ hf
      rw [map_smul]
      exact hf.scale a

theorem Refutes.toPolynomialCalculus (h : Refutes K R D) :
    PolynomialCalculus K R D 1 := by
  simpa only [boxPoly, prod_empty] using PC.toPolynomialCalculus h

end
end PCL
