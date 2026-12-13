/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.CollapseClosure
public import Lifting.AM.Cost
import Mathlib.Tactic.Ring

/-!
# Disjointness and the communication polynomial hierarchy

Polylogarithmic constant-error AM protocols for Disjointness are equivalent
to a polynomial AM simulation of every fixed level of the hierarchy.
The simulations hold for arbitrary input domains, uniformly over the
formulas and their fan-ins. This argument uses no rigidity assumption.
-/

@[expose] public section

namespace Cslib.Communication.Hierarchy.AM

/-- Polylogarithmic AM cost at the usual constant error on powers of two. -/
def PolyDisj : Prop :=
  ∃ K a : ℕ, ∀ t : ℕ, Has (K*(t+1)^a) (2/3) (1/3) (disj (2^t))

private theorem add_one (C t d : ℕ) :
    C*(t+1)^d + 1 ≤ (C+1)*(t+1)^d := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.pow_pos (Nat.succ_pos _)) _

/-- The complement of a cost-t protocol can be simulated at polynomial cost
if Disjointness has polylogarithmic AM cost. -/
theorem poly_complement (hd : PolyDisj) :
    ∃ A a : ℕ, ∀ {X Y : Type} {t : ℕ} {f : X → Y → Prop},
      Has t (2/3) (1/3) f → Has (A*(t+1)^a) (2/3) (1/3) (fun x y => ¬ f x y) := by
  obtain ⟨K, a, hK⟩ := hd
  obtain ⟨C, hc⟩ := complement
  refine ⟨C*((K+1)*(C+1)^a), a, ?_⟩
  intro X Y t f h
  apply (hc h (hK _)).raiseCost
  calc
    _ ≤ C * ((K+1)*(C*(t+1)+1)^a) := Nat.mul_le_mul_left C (add_one K _ a)
    _ ≤ C * ((K+1)*((C+1)*(t+1))^a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by rw [Nat.succ_mul]; omega) _))
    _ = _ := by rw [Nat.mul_pow]; ring

private theorem both_levels (hd : PolyDisj) (k : ℕ)
    (hs : ∃ C d : ℕ, ∀ {X Y : Type} {t : ℕ} {f : X → Y → Prop},
      S k t f → Has (C*(t+1)^d) (2/3) (1/3) f) :
    ∃ C d : ℕ, ∀ {X Y : Type} {t : ℕ} {f : X → Y → Prop},
      (S k t f ∨ P k t f) → Has (C*(t+1)^d) (2/3) (1/3) f := by
  obtain ⟨C, d, hc⟩ := hs
  obtain ⟨A, a, ha⟩ := poly_complement hd
  refine ⟨C + A*(C+1)^a, d + d*a, ?_⟩
  intro X Y t f h
  rcases h with h | h
  · exact (hc h).raiseCost (Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)))
  · have h' := ha (hc (f := fun x y => ¬ f x y) h)
    simp only [not_not] at h'
    apply h'.raiseCost
    calc
      _ ≤ A * ((C+1)*(t+1)^d)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (add_one C t d) _)
      _ = A*(C+1)^a * (t+1)^(d*a) := by rw [Nat.mul_pow, Nat.pow_mul, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _)
        (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))

private theorem guess_cost (B C t d : ℕ) :
    t + B*(t+1)*(C*(t+1)^d+1) ≤ (1+B*(C+1))*(t+1)^(d+1) := by
  have ht : t ≤ (t+1)^(d+1) := (Nat.le_succ _).trans
    (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  calc
    _ ≤ (t+1)^(d+1) + B*(t+1)*((C+1)*(t+1)^d) :=
      Nat.add_le_add ht (Nat.mul_le_mul_left _ (add_one _ _ _))
    _ = _ := by rw [pow_succ]; ring

/-- PHᶜᶜ ⊆ AMᶜᶜ from polylogarithmic AM protocols for Disjointness.
At each fixed k the cost is polynomial in the maximum log fan-in t. -/
theorem ph_subset_am (hd : PolyDisj) (k : ℕ) :
    ∃ C d : ℕ, ∀ {X Y : Type} {t : ℕ} {f : X → Y → Prop},
      (S k t f ∨ P k t f) → Has (C*(t+1)^d) (2/3) (1/3) f := by
  induction k with
  | zero =>
    apply both_levels hd
    refine ⟨0, 0, ?_⟩
    intro X Y t f hf
    apply Has.exact _ (by norm_num) (by norm_num)
    rw [S]
    refine ⟨fun _ => f, fun _ => by simpa only [S] using hf, ?_⟩
    simp [branch]
  | succ k ih =>
    apply both_levels hd
    obtain ⟨C, d, hc⟩ := ih
    obtain ⟨B, hb⟩ := existential_block
    refine ⟨1+B*(C+1), d+1, ?_⟩
    intro X Y t f hf
    rw [S] at hf
    obtain ⟨g, hg, he⟩ := hf
    let child (i) (x : X) (y : Y) := branch k (g i x y)
    have hall (i) : Has (C*(t+1)^d) (2/3) (1/3) (child i) := by
      apply hc
      by_cases hk : k = 0
      · left
        simpa only [child, branch, hk, ite_true] using hg i
      · right
        simpa only [P, child, branch, ite_eq_right hk, not_not] using hg i
    rw [show f = fun x y => ∃ i, child i x y from
      funext fun x => funext fun y => propext (he x y)]
    exact (hb hall).raiseCost (guess_cost _ _ _ _)

/-- Polylogarithmic budgets transfer for any family of predicates.
The constants in the AM budget depend only on the level, the original
budget and the assumed Disjointness protocol. -/
theorem polylog_simulation (hd : PolyDisj) (k C d : ℕ) :
    ∃ A a : ℕ, ∀ {X Y : ℕ → Type} {f : ∀ n, X n → Y n → Prop},
      (∀ n, S k (C*(Nat.clog 2 n+1)^d) (f n) ∨ P k (C*(Nat.clog 2 n+1)^d) (f n)) →
      ∀ n, Has (A*(Nat.clog 2 n+1)^a) (2/3) (1/3) (f n) := by
  obtain ⟨A, a, ha⟩ := ph_subset_am hd k
  refine ⟨A*(C+1)^a, d*a, ?_⟩
  intro X Y f hf n
  apply (ha (hf n)).raiseCost
  calc
    _ ≤ A * ((C+1)*(Nat.clog 2 n+1)^d)^a :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (add_one _ _ _) _)
    _ = _ := by rw [Nat.mul_pow, Nat.pow_mul, Nat.mul_assoc]

/-- The reverse direction already holds at Π₁, using the coordinate
of a common one as a certificate of non-disjointness. -/
theorem ph_subset_am_iff :
    (∀ k : ℕ, ∃ C d : ℕ, ∀ {X Y : Type} {t : ℕ} {f : X → Y → Prop},
      (S k t f ∨ P k t f) → Has (C*(t+1)^d) (2/3) (1/3) f) ↔ PolyDisj := by
  refine ⟨?_, ph_subset_am⟩
  intro h
  obtain ⟨C, d, hc⟩ := h 1
  refine ⟨C, d, fun t => hc (Or.inr ?_)⟩
  rw [P, S]
  refine ⟨fun i x y => x i = true ∧ y i = true, ?_, ?_⟩
  · intro i
    rw [S]
    exact ⟨fun x => x i = true, fun y => y i = true, fun _ _ => Iff.rfl⟩
  · simp [disj, branch, not_forall]

end Cslib.Communication.Hierarchy.AM
