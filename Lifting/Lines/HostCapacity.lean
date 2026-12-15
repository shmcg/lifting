/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.HostDefs
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting available proposals

At each layer a collision fixes one color. The two words meeting at the
collision also determine each other's bits on complementary sets of indices.
Storing the remaining bits in one word and using the vacated color slot gives
an injection from conflicting proposals times the set of colors to all proposals.
-/

public section

namespace Cslib.Communication.Lifting.Lines.Host

open Finset
open scoped Classical

variable {n : ℕ}

private noncomputable def blocked (x : State n) (t : Fin n) : Finset (Word n × Paint n) :=
  univ.filter fun u => ∃ j, j ≠ zero n ∧
    (weave t.val u.1 (x.perm (zero n)), u.2 t) = spot x j t

private theorem blocked_card (x : State n) (t : Fin n) :
    (blocked x t).card * (8 * n + 1) ≤ Fintype.card (Word n × Paint n) := by
  have pick (u : ↥(blocked x t)) : ∃ j,
      (weave t.val u.val.1 (x.perm (zero n)), u.val.2 t) = spot x j t := by
    obtain ⟨j, _, hj⟩ := (mem_filter.mp u.property).2
    exact ⟨j, hj⟩
  choose j hj using pick
  let encode : ↥(blocked x t) × Fin (8 * n + 1) → Word n × Paint n :=
    fun p => (weave t.val (x.perm (j p.1)) p.1.val.1, Function.update p.1.val.2 t p.2)
  have hinj : Function.Injective encode := by
    rintro ⟨u, a⟩ ⟨v, b⟩ heq
    have hw : weave t.val (x.perm (j u)) u.val.1 =
        weave t.val (x.perm (j v)) v.val.1 := congrArg Prod.fst heq
    have hc : Function.update u.val.2 t a =
        Function.update v.val.2 t b := congrArg Prod.snd heq
    obtain ⟨hu, hu'⟩ := Prod.mk.inj (hj u)
    obtain ⟨hv, hv'⟩ := Prod.mk.inj (hj v)
    -- The stored prefix and the fixed suffix of the hole determine the old source.
    have hj' : j u = j v := by
      apply x.perm.injective
      funext k
      by_cases hk : k.val < t.val
      · simpa only [weave, ite_eq_left hk] using congrFun hw k
      · have h₁ := congrFun hu k
        have h₂ := congrFun hv k
        simp only [weave, ite_eq_right hk] at h₁ h₂
        exact h₁.symm.trans h₂
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · funext k
        by_cases hk : k.val < t.val
        · rw [hj'] at hu
          have h₁ := congrFun hu k
          have h₂ := congrFun hv k
          simp only [weave, ite_eq_left hk] at h₁ h₂
          exact h₁.trans h₂.symm
        · simpa only [weave, ite_eq_right hk] using congrFun hw k
      · funext k
        by_cases hk : k = t
        · subst k
          rw [hj'] at hu'
          exact hu'.trans hv'.symm
        · simpa only [Function.update_of_ne hk] using congrFun hc k
    · simpa only [Function.update_self] using congrFun hc t
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective encode hinj

/-- At least a quarter of the proposals avoid both the distinguished
destination and every occupied lane, even without a safety assumption. -/
theorem capacity (hn : 0 < n) (x : State n) :
    Fintype.card (Word n × Paint n) ≤
      4 * (univ.filter (fun u : Word n × Paint n => u.1 ≠ zero n ∧ Available x u)).card := by
  let collisions := univ.biUnion (blocked x)
  let good := univ.filter (fun u : Word n × Paint n => u.1 ≠ zero n ∧ Available x u)
  let zeros := ({zero n} : Finset (Word n)) ×ˢ (univ : Finset (Paint n))
  have hcov : (univ : Finset (Word n × Paint n)) ⊆ good ∪ zeros ∪ collisions := by
    intro u _
    by_cases hu : u.1 = zero n
    · exact mem_union_left _ (mem_union_right _
        (mem_product.mpr ⟨mem_singleton.mpr hu, mem_univ _⟩))
    by_cases hav : Available x u
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hu, hav⟩))
    apply mem_union_right
    by_contra hbad
    apply hav
    intro j hj t ht
    exact hbad (mem_biUnion.mpr ⟨t, mem_univ _,
      mem_filter.mpr ⟨mem_univ _, j, hj, ht⟩⟩)
  have hcount : Fintype.card (Word n × Paint n) ≤ good.card + zeros.card + collisions.card := by
    rw [← card_univ]
    exact (card_le_card hcov).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le good zeros) _))
  have hcoll : 8 * collisions.card ≤ Fintype.card (Word n × Paint n) := by
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      _ = collisions.card * (8 * n) := by rw [Nat.mul_comm 8, Nat.mul_assoc]
      _ ≤ (∑ t, (blocked x t).card) * (8 * n + 1) :=
        Nat.mul_le_mul card_biUnion_le (Nat.le_succ _)
      _ = ∑ t, (blocked x t).card * (8 * n + 1) := sum_mul _ _ _
      _ ≤ ∑ _ : Fin n, Fintype.card (Word n × Paint n) :=
        sum_le_sum fun t _ => blocked_card x t
      _ = Fintype.card (Word n × Paint n) * n := by
        rw [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_comm]
  have hzero : 2 * zeros.card ≤ Fintype.card (Word n × Paint n) := by
    rw [Fintype.card_prod]
    simp only [zeros, card_product, card_singleton, one_mul, card_univ]
    apply Nat.mul_le_mul_right
    change 2 ≤ Fintype.card (Fin n → Bool)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (i := 1) (by decide : (2 : ℕ) > 0) hn
  change _ ≤ 4 * good.card
  omega

end Cslib.Communication.Lifting.Lines.Host
