module

public import Lifting.Index.Multilinear
public import Lifting.FourBit.Algebra.AlgebraRank
public import Mathlib.Analysis.Real.Sqrt

/-! Connect the shifted monomial basis to the coefficient convention used by
the Index lifting results. -/

@[expose] public section
noncomputable section
namespace FourBit.Algebra

open Finset Cslib.Communication.Lifting

variable {N A J K : Type*} [Field K] [Fintype N] [Fintype A] [Fintype J]

/-- Expanding each shifted monomial introduces only subsets of its support. -/
theorem below.coefficients {d : ℕ} {P : Cube N → K} (hp : below d P) :
    ∃ e : Finset N → K, (∀ S, d ≤ S.card → e S = 0) ∧
      ∀ z, evalMultilinear e z = P z := by
  classical
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hs, rfl⟩ := hf
    refine ⟨fun T => if T ∈ S.powerset then ∏ _ ∈ S \ T, (-1 : K) else 0, ?_, ?_⟩
    · intro T ht
      exact ite_eq_right fun h => ht.not_gt ((card_le_card (mem_powerset.mp h)).trans_lt hs)
    · intro z
      simp only [evalMultilinear, ite_mul, zero_mul, ← sum_filter, bit, sub_eq_add_neg]
      rw [Finset.prod_add, show univ.filter (fun T => T ∈ S.powerset) = S.powerset by ext; simp]
      simp [mul_comm]
  | zero => exact ⟨0, by simp, by simp [evalMultilinear]⟩
  | add x y hx hy ex ey =>
    obtain ⟨u, hu, eu⟩ := ex
    obtain ⟨v, hv, ev⟩ := ey
    refine ⟨u + v, fun S hs => by simp [hu S hs, hv S hs], fun z => ?_⟩
    rw [Pi.add_apply, ← eu, ← ev]
    simp only [evalMultilinear, Pi.add_apply, add_mul, sum_add_distrib]
  | smul r x hx ex =>
    obtain ⟨u, hu, eu⟩ := ex
    refine ⟨r • u, fun S hs => by simp [hu S hs], fun z => ?_⟩
    rw [Pi.smul_apply, ← eu]
    simp only [evalMultilinear, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

/-- A degree gap persists when answer labels are repeated or omitted. -/
theorem hard_relabel {R : Cube N → A → Prop} {d : ℕ}
    (h : ¬ ∃ e : A → Finset N → K, (∀ i S, d ≤ S.card → e i S = 0) ∧
      (∀ z i, ¬ R z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1)
    (label : J → A) : hard K (fun z j => R z (label j)) d := by
  classical
  intro P norm valid
  by_contra! hP
  choose e he ee using fun j => below.coefficients (hP j)
  let E (a : A) (S : Finset N) := ∑ j, if label j = a then e j S else 0
  have ev (a : A) (z : Cube N) :
      evalMultilinear (E a) z = ∑ j, if label j = a then P j z else 0 := by
    unfold E evalMultilinear
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases hj : label j = a
    · simp only [hj, ↓reduceIte]
      exact ee _ _
    · simp [hj]
  apply h
  refine ⟨E, fun a S hs => by simp [E, fun j => he j S hs], ?_, ?_⟩
  · intro z a hz
    rw [ev]
    apply sum_eq_zero
    intro j _
    split
    · next hja => exact valid j z (by simpa only [hja] using hz)
    · rfl
  · intro z
    simp_rw [ev]
    rw [sum_comm]
    simpa using norm z

/-- Four-bit analogue of the Index tiling lower bound. The hypothesis is the
same absence of a low-degree multilinear partition of unity. Tiling matrices
may overlap, have arbitrary field entries and use repeated answer labels. -/
theorem rank_sum_ge_of_no_partition {l : ℝ} (hl : 1 < l) (he : l ^ 6 = l + 1)
    (R : Cube N → A → Prop) {d : ℕ}
    (h : ¬ ∃ e : A → Finset N → K, (∀ i S, d ≤ S.card → e i S = 0) ∧
      (∀ z i, ¬ R z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1)
    (T : J → Matrix (N → Fin 4) (N → Fin 4) K) (label : J → A)
    (hv : ∀ j x y, T j x y ≠ 0 → R (fun n => SOSLift.Gadget.bit (x n) (y n)) (label j))
    (hs : ∑ j, T j = Matrix.of fun _ _ => (1 : K)) :
    (√l) ^ d ≤ ∑ j, ((T j).rank : ℝ) := by
  classical
  let u (x : Word N) := fun n => rowCode.symm (x n)
  let v (y : Word N) := fun n => colCode.symm (y n)
  let M (j : J) := (T j).submatrix u v
  have norm (x y) : ∑ j, M j x y = 1 := by
    simpa only [Matrix.sum_apply, M, Matrix.submatrix_apply, Matrix.of_apply] using
      congrArg (fun B => B (u x) (v y)) hs
  have valid (j x y) (hj : ¬ R (pi x y) (label j)) : M j x y = 0 := by
    by_contra hne
    apply hj
    simpa only [u, v, ← gadgetAgreement, Equiv.apply_symm_apply] using! hv j _ _ hne
  have hh := tilingLift hl he (hard_relabel h label) M norm valid
  have hp : 0 ≤ l := zero_le_one.trans hl.le
  have hh' : ((√l) ^ d) ^ 2 ≤ (∑ j, ((M j).rank : ℝ)) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hp]
    exact hh
  refine (le_of_sq_le_sq hh' (by positivity)).trans ?_
  exact sum_le_sum fun j _ => Nat.cast_le.mpr (Matrix.rank_submatrix_le (T j) u v)

end FourBit.Algebra
