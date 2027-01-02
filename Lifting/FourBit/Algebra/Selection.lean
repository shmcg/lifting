module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Lifting.FourBit.Algebra.Elimination

@[expose] public section
noncomputable section
open Finset
namespace FourBit.Algebra

variable {K X A S I J N : Type*} [Field K]
variable [Fintype N] [DecidableEq N] [Fintype X] [Fintype S] [Fintype A]
variable [Fintype I] [DecidableEq I] [DecidableEq A] [Fintype J]

def tensor {B C D T : Type*} [CommMonoid T]
    (f : B → C → D → T) (a : N → B) (i : N → C) (x : N → D) :=
  ∏ n, f (a n) (i n) (x n)

def mass (p : A → I → ℝ) (a : N → A) (i : N → I) := ∏ n, p (a n) (i n)

omit [DecidableEq N] in
theorem all_or_zero {T : Type*} [CommMonoidWithZero T] (P : N → Prop)
    [DecidablePred P] (f : N → T) :
    (∏ n, if P n then f n else 0) = if ∀ n, P n then ∏ n, f n else 0 := by
  split
  · next h => simp [h]
  · next h =>
    obtain ⟨n,hn⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ n) (ite_eq_right hn)

def dot (f : X → K) : (X → K) →ₗ[K] K where
  toFun g := ∑ x, f x * g x
  map_add' := by intros; simp [mul_add, sum_add_distrib]
  map_smul' := by intros; simp [mul_sum, mul_left_comm]

omit [Fintype A] [Fintype I] [DecidableEq A] in
theorem dual_tensor (f d : A → I → X → K)
    (dual : ∀ a i j, (∑ x, d a i x * f a j x) = if i = j then 1 else 0)
    (a : N → A) (i j : N → I) :
    dot (tensor d a i) (tensor f a j) = if i = j then 1 else 0 := by
  change (∑ x : N → X, (∏ n, d (a n) (i n) (x n)) *
            (∏ n, f (a n) (j n) (x n))) = _
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun n x => d (a n) (i n) x * f (a n) (j n) x)]
  simp_rw [dual]
  rw [all_or_zero (fun n => i n = j n) (fun _ => (1:K))]
  simp [funext_iff]

omit [Fintype A] [Fintype I] in
theorem law_tensor (p : A → I → ℝ) (q : S → ℝ) (a : S → A) (i : S → I)
    (law : ∀ b j, (∑ s, if (a s,i s) = (b,j) then q s else 0) = p b j)
    (b : N → A) (j : N → I) :
    (∑ s : N → S, if (a ∘ s, i ∘ s) = (b,j) then ∏ n, q (s n) else 0) =
      mass p b j := by
  unfold mass
  simp_rw [← law]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  rw [all_or_zero (fun n => (a (s n),i (s n)) = (b n,j n)) (fun n => q (s n))]
  simp [funext_iff, forall_and]

/-- Fix the label before forming the offers, so each factor may depend on
its own label. The other side's label can have any conditional law. -/
theorem one_side (p : A → I → ℝ) (q : S → ℝ) (a : S → A) (i : S → I)
    (law : ∀ b j, (∑ s, if (a s,i s) = (b,j) then q s else 0) = p b j)
    (hq : ∀ s, 0 < q s)
    (f d : A → I → X → K)
    (dual : ∀ b j k, (∑ x, d b j x * f b k x) = if j = k then 1 else 0)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (u : A → J → X → K) :
    ∃ (c : S → ℝ) (L : S → (X → K) →ₗ[K] K),
      (∀ s, 0 ≤ c s) ∧
      (∑ s, q s * c s) ≤ (∑ s, q s) * (∑ j, w j) ∧
      (∀ s, 0 < p (a s) (i s)) ∧
      (∀ s, L s (f (a s) (i s)) = 1) ∧
      (∀ s k, L s (f (a s) k) ≠ 0 → p (a s) k ≤ p (a s) (i s)) ∧
      (∀ s k j, L s (f (a s) k * u (a s) j) ≠ 0 →
        w j * p (a s) k ≤ p (a s) (i s) * c s) := by
  classical
  have hp (b j) : 0 ≤ p b j := by
    rw [← law]
    exact sum_nonneg fun s _ => by split <;> first | exact (hq s).le | exact le_rfl
  have hpos (s) : 0 < p (a s) (i s) := by
    rw [← law]
    apply sum_pos' (fun t _ => by split <;> first | exact (hq t).le | exact le_rfl)
    exact ⟨s, mem_univ _, by simpa using hq s⟩
  have push (t : A → I → ℝ) :
      (∑ s, q s * t (a s) (i s)) = ∑ b, ∑ j, p b j * t b j := by
    simp_rw [← law, sum_mul]
    simp_rw [show ∀ b, (∑ j, ∑ s, (if (a s, i s) = (b,j) then q s else 0) * t b j) =
      ∑ s, ∑ j, (if (a s, i s) = (b,j) then q s else 0) * t b j from fun _ => sum_comm]
    rw [sum_comm (f := fun b s => ∑ j, (if (a s, i s) = (b,j) then q s else 0) * t b j)]
    simp [ite_mul, ite_and]
  have offers (b : A) := eliminate (p b) (f b) (fun j => dot (d b j))
    (fun j => (dual b j j).trans (ite_eq_left rfl))
    (fun j k ne => (dual b j k).trans (ite_eq_right ne))
    (fun r : I × J => w r.2 * p b r.1) (fun r => mul_nonneg (hw _) (hp _ _))
    univ (fun r : I × J => f b r.1 * u b r.2)
  choose C L non cost diag tri kill using offers
  let t : A → I → ℝ := fun b j => C b j / p b j
  have ht (s) : p (a s) (i s) * t (a s) (i s) = C (a s) (i s) :=
    mul_div_cancel₀ _ (hpos s).ne'
  refine ⟨fun s => t (a s) (i s), fun s => L (a s) (i s),
    fun s => div_nonneg (non _ _) (hp _ _), ?_, hpos, fun _ => diag _ _, ?_, ?_⟩
  · rw [push t, sum_mul, push (fun _ _ => ∑ j, w j)]
    apply sum_le_sum
    intro b _
    refine le_trans (b := ∑ j, C b j) (sum_le_sum ?_) ?_
    · intro j _
      by_cases h : p b j = 0
      · simpa [h] using non b j
      · exact le_of_eq (mul_div_cancel₀ _ h)
    · simpa [Fintype.sum_prod_type, sum_mul, mul_sum, mul_comm] using cost b
  · intro s k h
    by_contra! lt
    apply h
    apply tri
    intro j hj
    exact (dual _ _ _).trans (ite_eq_right (by rintro rfl; exact lt.not_ge hj))
  · intro s k j h
    rw [ht]
    exact kill _ _ (k,j) (mem_univ _) h

theorem pick [Nonempty S] (q a b : S → ℝ) (C : ℝ)
    (hq : ∀ s, 0 < q s) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (ca : (∑ s, q s * a s) ≤ (∑ s, q s) * C)
    (cb : (∑ s, q s * b s) ≤ (∑ s, q s) * C) :
    ∃ s, a s * b s ≤ C ^ 2 := by
  have hh : ∃ s, a s + b s ≤ C + C := by
    by_contra! h
    have hlt := sum_lt_sum_of_nonempty univ_nonempty
      (fun s _ => mul_lt_mul_of_pos_left (h s) (hq s))
    simp only [mul_add, sum_add_distrib, ← sum_mul] at hlt
    linarith
  obtain ⟨s, hs⟩ := hh
  refine ⟨s, ?_⟩
  nlinarith [sq_nonneg (a s - b s), mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ C+C+(a s+b s) by linarith [ha s,hb s])]

end FourBit.Algebra
