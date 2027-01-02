module
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Span.Basic
public import Lifting.Index.Multilinear

/-! # Shifted monomials, degree bounds and partitions of unity -/

@[expose] public section
noncomputable section
open Finset Cslib.Communication.Lifting

namespace FourBit.Algebra
variable {N A J K : Type*} [Field K] [Fintype N] [Fintype A] [Fintype J]

abbrev Cube (N : Type*) := N → Bool
def bit (x : Bool) : K := if x then 1 else 0

/-- Degree strictly below d, using the shifted squarefree monomial basis
of the cube. Complementing variables preserves the degree filtration. -/
def below (d : ℕ) (P : Cube N → K) : Prop :=
  P ∈ Submodule.span K {f : Cube N → K | ∃ t : Finset N, t.card < d ∧
    f = fun z => ∏ n ∈ t, ((bit (z n) : K) - 1)}

/-- A lower bound d on the Nullstellensatz degree of a search relation. -/
def hard (K : Type*) [Field K] (R : Cube N → A → Prop) (d : ℕ) : Prop :=
  ∀ P : A → Cube N → K, (∀ z, ∑ j, P j z = 1) →
    (∀ j z, ¬ R z j → P j z = 0) → ∃ j, ¬ below d (P j)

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
  let Q (a : A) := ∑ j with label j = a, P j
  have hQ (a : A) : below d (Q a) := Submodule.sum_mem _ fun j _ => hP j
  choose e he ee using fun a => below.coefficients (hQ a)
  apply h
  refine ⟨e, he, ?_, ?_⟩
  · intro z a hz
    simp only [ee, Q, Finset.sum_apply]
    exact sum_eq_zero fun j hj => valid j z (by simpa only [(mem_filter.mp hj).2] using hz)
  · intro z
    simp only [ee, Q, Finset.sum_apply]
    exact (sum_fiberwise univ label (fun j => P j z)).trans (norm z)

end FourBit.Algebra

namespace AlgebraicCycle
open FourBit.Algebra
variable {K N : Type*} [Field K] [DecidableEq N]

/-- Every product supported on fewer than d coordinates has degree below d,
even in characteristic two. -/
theorem prod_below (s : Finset N) (f : N → Bool → K) {d : ℕ} (hs : s.card < d) :
    below d (fun z => ∏ n ∈ s, f n (z n)) := by
  have eq : (fun z : Cube N => ∏ n ∈ s, f n (z n)) =
      ∑ t ∈ s.powerset, ((∏ i ∈ t, (f i true - f i false)) * ∏ i ∈ s \ t, f i true) •
        (fun z : Cube N => ∏ i ∈ t, ((bit (z i) : K) - 1)) := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    trans ∏ i ∈ s, ((f i true - f i false) * ((bit (z i) : K) - 1) + f i true)
    · apply prod_congr rfl
      intro i _
      cases z i <;> simp [bit]
    · rw [Finset.prod_add]
      apply sum_congr rfl
      intro t _
      rw [prod_mul_distrib]
      ring
  rw [eq]
  unfold below
  apply Submodule.sum_mem
  intro t ht
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨t, (card_le_card (mem_powerset.mp ht)).trans_lt hs, rfl⟩

variable [Fintype N]

/-- Converse to FourBit.Algebra.below.coefficients. -/
theorem below_eval {d : ℕ} (e : Finset N → K) (he : ∀ t, d ≤ t.card → e t = 0) :
    below d (evalMultilinear e) := by
  have heq : evalMultilinear e =
      ∑ t, (e t) • (fun z : Cube N => ∏ i ∈ t, (bit (z i) : K)) := by
    funext z
    simp only [evalMultilinear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,bit]
  rw [heq]
  unfold below
  apply Submodule.sum_mem
  intro t _
  by_cases h : t.card < d
  · exact Submodule.smul_mem _ _ (prod_below t (fun _ b => (bit b : K)) h)
  · rw [he t (le_of_not_gt h),zero_smul]
    exact Submodule.zero_mem _

variable {A : Type*} [Fintype A]

theorem hard_iff {R : Cube N → A → Prop} {d : ℕ} :
    hard K R d ↔ ¬ ∃ e : A → Finset N → K, (∀ i S, d ≤ S.card → e i S = 0) ∧
      (∀ z i, ¬ R z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  constructor
  · rintro h ⟨e,hc,hv,hn⟩
    obtain ⟨i,hi⟩ := h (fun i => evalMultilinear (e i)) hn (fun i z => hv z i)
    exact hi (below_eval _ (hc i))
  · intro h
    exact hard_relabel h (id : A → A)

end AlgebraicCycle
