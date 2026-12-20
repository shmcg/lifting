import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Tseitin characters

For a small shore S the corresponding signed character is the sign of the
parity of violations on S. Its support in the Walsh basis is the edge cut.
Only the incidence system is needed for this argument.
-/
namespace PCL

open Finset
open scoped symmDiff
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (star : V → Finset I) (charge : V → ZMod 2)

def cut (S : Finset V) : Finset I :=
  univ.filter fun e => (∑ v ∈ S, if e ∈ star v then (1 : ZMod 2) else 0) ≠ 0

/-- A gap in the sizes of shores that have a small boundary. -/
def ShoreGap (d : ℕ) : Prop :=
  ∀ S : Finset V, 3*S.card ≤ 2*Fintype.card V →
    (cut star S).card ≤ d → 3*S.card < Fintype.card V

namespace TS

def coeff (S : Finset V) (e : I) :=
  ∑ v ∈ S, if e ∈ star v then (1 : ZMod 2) else 0

def parity (S : Finset V) (z : I → Bool) :=
  (∑ v ∈ S, charge v) + ∑ e, coeff star S e * (if z e then (1 : ZMod 2) else 0)

def sign (u : ZMod 2) : ℚ := if u = 0 then 1 else -1

omit [Fintype V] [DecidableEq V] in
lemma cut_mem (S : Finset V) (e : I) :
    e ∈ cut star S ↔ coeff star S e ≠ 0 := by
  simp [cut, coeff]

lemma sum_delta (f : V → ZMod 2) (A B : Finset V) :
    ∑ v ∈ A ∆ B, f v = (∑ v ∈ A, f v) + ∑ v ∈ B, f v := by
  rw [← Fintype.sum_ite_mem, ← Fintype.sum_ite_mem A, ← Fintype.sum_ite_mem B,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro v _
  have hz : ∀ u : ZMod 2, u + u = 0 := by decide
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> simp [mem_symmDiff, ha, hb, hz]

omit [Fintype I] in
lemma coeff_delta (S T : Finset V) (e : I) :
    coeff star (S ∆ T) e = coeff star S e + coeff star T e :=
  sum_delta _ S T

lemma cut_delta (S T : Finset V) :
    cut star (S ∆ T) ⊆ cut star S ∪ cut star T := by
  intro e he
  simp only [cut_mem, mem_union, coeff_delta] at *
  by_contra! h
  exact he (by rw [h.1, h.2, zero_add])

lemma parity_delta (S T : Finset V) (z : I → Bool) :
    parity star charge (S ∆ T) z = parity star charge S z + parity star charge T z := by
  simp only [parity, sum_delta, coeff_delta, add_mul, sum_add_distrib]
  exact add_add_add_comm _ _ _ _

omit [Fintype V] [DecidableEq V] in
lemma parity_singleton (v : V) (z : I → Bool) :
    parity star charge {v} z = charge v + ∑ e ∈ star v, if z e then (1 : ZMod 2) else 0 := by
  simp only [parity, coeff, sum_singleton]
  rw [← Fintype.sum_ite_mem (star v)]
  congr 1
  apply sum_congr rfl
  intro e _
  by_cases h : e ∈ star v <;> simp [h]

lemma sign_shift (u v : ZMod 2) (hv : v ≠ 0) :
    sign (u + v) = -sign u := by
  have hu : u + v = 0 ↔ u ≠ 0 := (by decide : ∀ a b : ZMod 2, b ≠ 0 → (a+b=0 ↔ a ≠ 0)) u v hv
  by_cases h : u = 0 <;> simp [sign, hu, h, hv]

omit [Fintype V] [DecidableEq V] in
lemma parity_dep (S : Finset V) {z z' : I → Bool}
    (h : ∀ e ∈ cut star S, z e = z' e) :
    parity star charge S z = parity star charge S z' := by
  unfold parity
  congr 1
  apply sum_congr rfl
  intro e _
  by_cases ha : coeff star S e = 0
  · simp [ha]
  · rw [h e ((cut_mem ..).2 ha)]

def flipEdge (e : I) (z : I → Bool) : I → Bool :=
  fun i => if i = e then !z i else z i

omit [Fintype I] in
lemma flipEdge_flip (e : I) (z : I → Bool) : flipEdge e (flipEdge e z) = z := by
  funext i
  by_cases h : i = e <;> simp [flipEdge, h]

omit [Fintype V] [DecidableEq V] in
lemma parity_flip (S : Finset V) (e : I) (z : I → Bool) :
    parity star charge S (flipEdge e z) = parity star charge S z + coeff star S e := by
  have hx (i : I) :
      coeff star S i * (if flipEdge e z i then (1 : ZMod 2) else 0) =
      coeff star S i * (if z i then (1 : ZMod 2) else 0) +
      (if i = e then coeff star S i else 0) := by
    by_cases h : i = e
    · subst i
      have hz : ∀ u : ZMod 2, u + u = 0 := by decide
      cases hu : z e <;> simp [flipEdge, hu, hz]
    · simp [flipEdge, h]
  simp only [parity, hx, sum_add_distrib, Fintype.sum_ite_eq', add_assoc]

def small (V : Type) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  univ.filter fun S => 3*S.card < Fintype.card V

def visible (F : Finset I) :=
  (small V).filter fun S => cut star S ⊆ F

lemma visible_mem (F : Finset I) (S : Finset V) :
    S ∈ visible star F ↔ 3*S.card < Fintype.card V ∧ cut star S ⊆ F := by
  simp [visible, small]

lemma visible_delta {d : ℕ} (gap : ShoreGap star d) {F : Finset I} (hF : F.card ≤ d)
    {S T : Finset V} (hS : S ∈ visible star F) (hT : T ∈ visible star F) :
    S ∆ T ∈ visible star F := by
  obtain ⟨h₁,h₂⟩ := (visible_mem ..).1 hS
  obtain ⟨h₃,h₄⟩ := (visible_mem ..).1 hT
  have hs : cut star (S ∆ T) ⊆ F :=
    (cut_delta star S T).trans (union_subset h₂ h₄)
  have hl := (card_le_card (symmDiff_subset_union (s := S) (t := T))).trans
    (card_union_le S T)
  exact (visible_mem ..).2 ⟨gap _ (by omega) ((card_le_card hs).trans hF), hs⟩

lemma cancel {X : Type} (s : Finset X) (τ : X → X) (f : X → ℚ)
    (hs : ∀ i ∈ s, τ i ∈ s) (ht : ∀ i, τ (τ i) = i)
    (hf : ∀ i ∈ s, f (τ i) = - f i) : ∑ i ∈ s, f i = 0 := by
  have h : (∑ i ∈ s, f i) = ∑ i ∈ s, -f i := by
    refine sum_nbij' τ τ hs hs (fun i _ => ht i) (fun i _ => ht i) ?_
    intro i hi
    rw [hf i hi, neg_neg]
  rw [sum_neg_distrib] at h
  linarith

lemma visible_cancel {d : ℕ} (gap : ShoreGap star d) {F : Finset I} (hF : F.card ≤ d)
    (z : I → Bool) {T : Finset V} (hT : T ∈ visible star F)
    (had : parity star charge T z ≠ 0) :
    ∑ S ∈ visible star F, sign (parity star charge S z) = 0 := by
  refine cancel _ (· ∆ T) _ (fun _ h => visible_delta star gap hF h hT)
    (fun S => by simp) ?_
  intro S _
  rw [parity_delta, sign_shift _ _ had]

end TS
end PCL
