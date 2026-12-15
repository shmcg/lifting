/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.HostCapacity

/-!
# Exchanging a route with the missing source

Swapping a destination with the distinguished word exchanges two sources.
A proposal also specifies the lane of the new route at each level. Store
the old lane word in the reverse proposal, so the exchange is an involution.
Taking the identity on rejected proposals keeps the domain a product.
-/

@[expose] public section

namespace Cslib.Communication.Lifting.Lines.Host

open Finset
open scoped Classical

/-- A permutation together with chosen lanes that separate all nonzero routes. -/
abbrev Good (n : ℕ) := {x : State n // Safe x}

noncomputable instance (n : ℕ) : Fintype (State n) :=
  Fintype.ofEquiv (Equiv.Perm (Word n) × (Word n → Paint n))
    ⟨fun x => ⟨x.1, x.2⟩, fun x => (x.perm, x.color), fun _ => rfl, fun _ => rfl⟩

noncomputable instance (n : ℕ) : Fintype (Good n) := by
  unfold Good
  infer_instance

instance (n : ℕ) : Nonempty (Good n) := by
  refine ⟨⟨⟨Equiv.refl _, fun _ _ => 0⟩, ?_⟩⟩
  intro i j _ _ t h
  have heq : weave t.val i i = weave t.val j j := congrArg Prod.fst h
  funext k
  simpa only [weave, ite_self] using congrFun heq k

variable {n : ℕ}

/-- Replace the route to the proposed destination by one starting at the hole. -/
noncomputable def replaceRoute (x : State n) (u : Word n × Paint n) : State n :=
  ⟨(Equiv.swap (zero n) u.1).trans x.perm, Function.update x.color u.1 u.2⟩

private theorem replaceRoute_twice (x : State n) (u : Word n × Paint n) :
    replaceRoute (replaceRoute x u) (u.1, x.color u.1) = x := by
  unfold replaceRoute
  congr 1
  · ext i
    simp only [Equiv.trans_apply, Equiv.swap_apply_self]
  · exact (Function.update_idem _ _ _).trans (Function.update_eq_self _ _)

private theorem spot_replace_ne (x : State n) (u : Word n × Paint n)
    {i : Word n} (hi : i ≠ zero n) (hiu : i ≠ u.1) (t : Fin n) :
    spot (replaceRoute x u) i t = spot x i t := by
  simp only [replaceRoute, spot, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi hiu,
    Function.update_of_ne hiu]

private theorem spot_replace (x : State n) (u : Word n × Paint n) (t : Fin n) :
    spot (replaceRoute x u) u.1 t = (weave t.val u.1 (x.perm (zero n)), u.2 t) := by
  simp only [replaceRoute, spot, Equiv.trans_apply, Equiv.swap_apply_right, Function.update_self]

/-- Accept an exchange when the replacement routing is safe. -/
def valid (x : Good n) (u : Word n × Paint n) : Prop :=
  Safe (replaceRoute x.val u) ∧ u.1 ≠ zero n

private theorem valid_of_available (x : Good n) (u : Word n × Paint n)
    (hu : u.1 ≠ zero n ∧ Available x.val u) : valid x u := by
  refine ⟨?_, hu.1⟩
  intro i j hi hj t h
  by_cases hiu : i = u.1
  · subst i
    by_cases hju : j = u.1
    · exact hju.symm
    rw [spot_replace, spot_replace_ne _ _ hj hju] at h
    exact (hu.2 j hj t h).elim
  rw [spot_replace_ne _ _ hi hiu] at h
  by_cases hju : j = u.1
  · subst j
    rw [spot_replace] at h
    exact (hu.2 i hi t h.symm).elim
  rw [spot_replace_ne _ _ hj hju] at h
  exact x.property i j hi hj t h

/-- At least a quarter of the proposals are accepted at each routing. -/
theorem mass (hn : 0 < n) (x : Good n) :
    Fintype.card (Word n × Paint n) ≤ 4 * (univ.filter (valid x)).card := by
  refine (capacity hn x.val).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  exact fun u hu => mem_filter.mpr ⟨mem_univ _, valid_of_available x u (mem_filter.mp hu).2⟩

/-- Exchange a valid proposal with its reverse. Invalid proposals stay fixed. -/
noncomputable def step (p : Good n × (Word n × Paint n)) : Good n × (Word n × Paint n) :=
  if h : valid p.1 p.2 then
    (⟨replaceRoute p.1.val p.2, h.1⟩, p.2.1, p.1.val.color p.2.1)
  else p

private theorem step_valid (x : Good n) (u : Word n × Paint n) (h : valid x u) :
    step (x, u) = (⟨replaceRoute x.val u, h.1⟩, u.1, x.val.color u.1) := by
  exact dite_eq_left h

/-- The uniform distribution on routings and proposals is invariant under exchange. -/
theorem involutive_step (n : ℕ) : Function.Involutive (step (n := n)) := by
  rintro ⟨x, u⟩
  by_cases h : valid x u
  · let y : Good n := ⟨replaceRoute x.val u, h.1⟩
    let v := (u.1, x.val.color u.1)
    have back : replaceRoute y.val v = x.val := replaceRoute_twice _ _
    have hrev : valid y v := ⟨back.symm ▸ x.property, h.2⟩
    rw [step_valid x u h]
    change step (y, v) = (x, u)
    rw [step_valid y v hrev]
    exact Prod.ext (Subtype.ext back) (Prod.ext rfl (Function.update_self _ _ _))
  · have hs : step (x, u) = (x, u) := dite_eq_right h
    rw [hs, hs]

/-- The reverse of an accepted proposal is itself accepted. -/
theorem step_valid_rev (x : Good n) (u : Word n × Paint n) (h : valid x u) :
    valid (step (x, u)).1 (step (x, u)).2 := by
  rw [step_valid x u h]
  exact ⟨(replaceRoute_twice x.val u).symm ▸ x.property, h.2⟩

/-- A valid exchange moves the hole and leaves all the other nonzero routes unchanged. -/
theorem spec (x : Good n) (u : Word n × Paint n) (h : valid x u) :
    let y := (step (x, u)).1
    (step (x, u)).2.1 = u.1 ∧ x.val.perm (zero n) ≠ y.val.perm (zero n) ∧
      u.1 ≠ zero n ∧ ∀ i, i ≠ zero n → i ≠ u.1 →
        x.val.perm i = y.val.perm i ∧ x.val.color i = y.val.color i := by
  rw [step_valid x u h]
  refine ⟨rfl, ?_, h.2, ?_⟩
  · simp only [replaceRoute, Equiv.trans_apply, Equiv.swap_apply_left]
    exact x.val.perm.injective.ne h.2.symm
  · intro i hi hiu
    simp only [replaceRoute, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hi hiu,
      Function.update_of_ne hiu, and_self]

end Cslib.Communication.Lifting.Lines.Host
