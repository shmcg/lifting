/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.Tribes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Promise Tribes with a single Bob input

Give each old row its own segment of the new columns. Bob concatenates
his rows, and Alice selects one segment in each row. Repeating columns
turns any nonempty intersection into a large one. Applying the joint
lower bound at a smaller scale pays for both operations.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open Filter Finset
open scoped Classical

/-- Completeness on `yes`, soundness on `no`, and no condition outside
their union. The public tape and the rectangle model are as in `Has`. -/
def HasPromise {X Y : Type} (c : ℕ) (a b : ℝ) (yes no : X → Y → Prop) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (g : R → X → Y → Prop),
    (∀ ρ, S 1 c (g ρ)) ∧
    (∀ x y, yes x y → a ≤ prob (fun ρ => g ρ x y)) ∧
    (∀ x y, no x y → prob (fun ρ => g ρ x y) ≤ b)

/-- At least d common ones. -/
def dense (n d : ℕ) (x y : Word n) : Prop :=
  d ≤ (univ.filter fun j => x j = true ∧ y j = true).card

/-- Each Alice row meets Bob's single word in at least d positions. -/
def denseRows (r n d : ℕ) (x : Fin r → Word n) (y : Word n) : Prop :=
  ∀ i, dense n d (x i) y

/-- At least one Alice row is disjoint from Bob's single word. -/
def emptyRow (r n : ℕ) (x : Fin r → Word n) (y : Word n) : Prop :=
  ∃ i, disj n (x i) y

theorem HasPromise.pull {X Y U V : Type} {yes no : U → V → Prop} {f : X → Y → Prop}
    {c : ℕ} {a b b' : ℝ} (h : HasPromise c a b yes no)
    (l : X → U) (r : Y → V) (hy : ∀ x y, f x y → yes (l x) (r y))
    (hn : ∀ x y, ¬ f x y → no (l x) (r y)) (hb : b ≤ b') :
    Has c a b' f := by
  obtain ⟨R, i, j, g, hg, h₁, h₂⟩ := h
  exact ⟨R, i, j, fun ρ x y => g ρ (l x) (r y), fun ρ => (hg ρ).pull l r,
    fun x y h => h₁ _ _ (hy x y h), fun x y h => (h₂ _ _ (hn x y h)).trans hb⟩

private theorem segments {r m n N d : ℕ} (hr : 0 < r) (hn : 0 < n) (hd : 0 < d)
    (hm : r ≤ m) (hw : r*(n*d) ≤ N) :
    ∃ (A : (Fin r → Word n) → Fin m → Word N) (B : (Fin r → Word n) → Word N)
      (row : Fin m → Fin r), Function.Surjective row ∧
      (∀ x y i, disj n (x (row i)) (y (row i)) → disj N (A x i) (B y)) ∧
      (∀ x y i, ¬ disj n (x (row i)) (y (row i)) → dense N d (A x i) (B y)) := by
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let row := Function.invFun (Fin.castLEEmb hm)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r × Fin n × Fin d) ≤ Fintype.card (Fin N) by simpa)
  let p := Function.invFun e
  have hp : ∀ j, p (e j) = j := Function.leftInverse_invFun e.injective
  let A := fun (x : Fin r → Word n) (i : Fin m) (j : Fin N) =>
    if (p j).1 = row i then x (row i) (p j).2.1 else false
  let B := fun (y : Fin r → Word n) (j : Fin N) => y (p j).1 (p j).2.1
  refine ⟨A, B, row, Function.invFun_surjective (Fin.castLEEmb hm).injective, ?_, ?_⟩
  · intro x y i h j hj
    by_cases he : (p j).1 = row i
    · apply h (p j).2.1
      simpa only [A, B, he, ite_true] using hj
    · simp [A, he] at hj
  · intro x y i h
    obtain ⟨j, hx, hy⟩ : ∃ j, x (row i) j = true ∧ y (row i) j = true := by
      by_contra h'
      exact h (fun j hj => h' ⟨j, hj⟩)
    unfold dense
    let copies := fun k : Fin d => e (row i, j, k)
    have hcopy : Function.Injective copies := fun k l he =>
      congrArg (fun z => z.2.2) (e.injective he)
    rw [← Fintype.card_fin d, ← card_univ]
    refine card_le_card_of_injOn copies ?_ hcopy.injOn
    intro k _
    exact mem_filter.mpr ⟨mem_univ _, by simp [A, B, copies, hp, hx, hy]⟩

private theorem triple_le_pow {t : ℕ} (ht : 4 ≤ t) : 3*t ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

private theorem promise_padding {t s c : ℕ} (ht : 4 ≤ t) (hs : 0 < s) (hle : s ≤ 3*t)
    (hc : HasPromise c (2/3) (1/3) (denseRows (2^s) (2^(3*t)) s)
            (emptyRow (2^s) (2^(3*t))) ∨
          HasPromise c (2/3) (1/3) (emptyRow (2^s) (2^(3*t)))
            (denseRows (2^s) (2^(3*t)) s) ∨
          HasPromise c (2/3) (1/(2:ℝ)^s) (disj (2^(3*t))) (dense (2^(3*t)) s)) :
    Has c (2/3) (1/3) (tribesRect (2^(s/3)) (2^t)) ∨
    Has c (2/3) (1/3) (fun x y => ¬ tribesRect (2^(s/3)) (2^t) x y) ∨
    Has c (2/3) (1/(2:ℝ)^(s/3)) (disj (2^t)) := by
  have hm : 2^(s/3) ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
  have hw : 2^(s/3) * (2^t*s) ≤ 2^(3*t) := by
    calc
      _ ≤ 2^t * (2^t*2^t) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.mul_le_mul_left _ (hle.trans (triple_le_pow ht)))
      _ = _ := by rw [← pow_add, ← pow_add, show t+(t+t) = 3*t by omega]
  obtain ⟨A, B, row, surj, he, hd⟩ :=
    segments (Nat.two_pow_pos (s/3)) (Nat.two_pow_pos t) hs hm hw
  have allHit (x y) (h : tribesRect (2^(s/3)) (2^t) x y) :
      denseRows (2^s) (2^(3*t)) s (A x) (B y) := by
    intro i
    obtain ⟨j, hj⟩ := h (row i)
    exact hd _ _ i fun hempty => hempty j hj
  have someEmpty (x y) (h : ¬ tribesRect (2^(s/3)) (2^t) x y) :
      emptyRow (2^s) (2^(3*t)) (A x) (B y) := by
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨k, rfl⟩ := surj i
    exact ⟨k, he _ _ k fun j hj => hi ⟨j, hj⟩⟩
  rcases hc with h|h|h
  · exact Or.inl (h.pull A B allHit someEmpty le_rfl)
  · exact Or.inr (Or.inl (h.pull A B someEmpty (fun x y h => allHit x y (not_not.mp h)) le_rfl))
  · let i : Fin (2^s) := ⟨0, Nat.two_pow_pos _⟩
    refine Or.inr (Or.inr (h.pull (fun x => A (fun _ => x) i)
      (fun y => B (fun _ => y)) (fun x y => he (fun _ => x) (fun _ => y) i)
      (fun x y => hd (fun _ => x) (fun _ => y) i) ?_))
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- The joint lower bound still holds if Bob has the same word on every
row and the all-intersecting case requires at least s(t) common ones in
each row. For Disjointness, soundness is needed only at intersection
sizes at least s(t). -/
theorem promise_joint_lower_bound (rigid : WalshRigidity) {P q : ℕ}
    (codes : GoodSquares P q) (hq : 1 ≤ q) (s : ℕ → ℕ)
    (hdiv : Tendsto s atTop atTop) (hs : ∀ᶠ t in atTop, s t ≤ t) :
    ∃ K : ℕ, 0 < K ∧ ∀ T : ℕ, ∃ t ≥ T, ∀ c,
      (HasPromise c (2/3) (1/3) (denseRows (2^(s t)) (2^t) (s t))
         (emptyRow (2^(s t)) (2^t)) ∨
       HasPromise c (2/3) (1/3) (emptyRow (2^(s t)) (2^t))
         (denseRows (2^(s t)) (2^t) (s t)) ∨
       HasPromise c (2/3) (1/(2:ℝ)^(s t)) (disj (2^t)) (dense (2^t) (s t))) →
        t^2*s t ≤ K*c^2 := by
  let u (t : ℕ) := s (3*t) / 3
  have h₃ : Tendsto (fun t : ℕ => 3*t) atTop atTop :=
    tendsto_atTop_mono (fun t => show id t ≤ 3*t by simp; omega) tendsto_id
  have hu : Tendsto u atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(hdiv.comp h₃).eventually (eventually_ge_atTop (b*3))] with t ht
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr ht
  have hle : ∀ᶠ t in atTop, u t ≤ t := by
    filter_upwards [h₃.eventually hs] with t ht
    unfold u
    omega
  obtain ⟨K, hk, hbound⟩ := joint_lower_bound rigid codes hq u hu hle
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((h₃.eventually hs).and
    (hu.eventually (eventually_ge_atTop 1)))
  refine ⟨54*K, by positivity, fun T => ?_⟩
  obtain ⟨t, ht, hb⟩ := hbound (T+L+4)
  obtain ⟨hts, htu⟩ := hL t (by omega)
  have hu' : s (3*t) ≤ 6*u t := by unfold u at *; omega
  refine ⟨3*t, by omega, fun c hc => ?_⟩
  have hcost := hb c (promise_padding (by omega) (by unfold u at htu; omega) hts hc)
  calc
    _ ≤ (3*t)^2*(6*u t) := Nat.mul_le_mul_left _ hu'
    _ = 54*(t^2*u t) := by ring
    _ ≤ 54*(K*c^2) := Nat.mul_le_mul_left _ hcost
    _ = _ := by rw [Nat.mul_assoc]

end Cslib.Communication.Hierarchy.AM
