module

public import Lifting.Collision.Word
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Fixed-label collision protocols

Use Cslib's binary deterministic communication trees. The integer budget
`b` is the ceiling of log₂(number of pigeons) plus the maximum tree depth.
There is no communication to decode an output after a collision. Indexing
the fixed labels by ordered tuples is equivalent to indexing by subsets:
one may pick one listing of each subset since all listings have the same
collision event.
-/

@[expose] public section

namespace Collision
open Cslib Cslib.Communication
open Fintype

variable {X Y Z : Type} {k b : ℕ} {R : X → Y → Z → Prop}

/-- The relation admits a fixed-label `k`-collision protocol of at most `b` bits. -/
def Cost (k b : ℕ) (R : X → Y → Z → Prop) : Prop :=
  ∃ (P H : Type) (_ : Fintype P) (_ : Fintype H) (c : ℕ) (π : P → Protocol X Y H),
    0 < card H ∧ card P = (k-1)*card H+1 ∧
    card P * 2^c ≤ 2^b ∧
    (∀ i, (π i).depth ≤ c) ∧
    ∀ e : Fin k → P, Function.Injective e → ∃ a : Z, ∀ x y,
       (∀ i j, (π (e i)).run x y = (π (e j)).run x y) → R x y a

/-- Increasing the budget preserves solvability. -/
theorem Cost.mono {b' : ℕ} (hc : Cost k b R) (hb : b ≤ b') : Cost k b' R := by
  obtain ⟨P,H,p,h,c,π,hH,hP,hb',hd,ha⟩ := hc
  exact ⟨P,H,p,h,c,π,hH,hP,hb'.trans (Nat.pow_le_pow_right (by decide) hb),hd,ha⟩

/-- Every relation solved by such a protocol is total. -/
theorem Cost.total (hc : Cost k b R) (x : X) (y : Y) : ∃ a, R x y a := by
  classical
  obtain ⟨P,H,p,h,c,π,_,hP,_,_,ha⟩ := hc
  let S (j : H) := Finset.univ.filter fun i => (π i).run x y = j
  have hlarge : ∃ j, k ≤ (S j).card := by
    by_contra hn
    have hu : Finset.univ ⊆ Finset.univ.biUnion S := by
      intro i _
      exact Finset.mem_biUnion.mpr ⟨(π i).run x y, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have hl := (Finset.card_le_card hu).trans
      (Finset.card_biUnion_le_card_mul _ S (k-1) fun j _ => by
        have : ¬ k ≤ (S j).card := fun h => hn ⟨j,h⟩
        omega)
    rw [Finset.card_univ, Finset.card_univ, Nat.mul_comm] at hl
    omega
  obtain ⟨j,hj⟩ := hlarge
  obtain ⟨e⟩ : Nonempty (Fin k ↪ S j) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hj)
  obtain ⟨a,ha'⟩ := ha (fun i => (e i).val) (Subtype.val_injective.comp e.injective)
  have hit (i) : (π (e i).val).run x y = j := (Finset.mem_filter.mp (e i).property).2
  exact ⟨a,ha' x y fun i j' => (hit i).trans (hit j').symm⟩

private theorem enough {P H : Type} [Fintype P] [Fintype H] (hk : 2 ≤ k)
    (hp : card P = (k-1)*card H+1) (hh : 0 < card H) :
    card H ≤ card P ∧ k ≤ card P := by
  have h := Nat.mul_le_mul_right (card H) (show 1 ≤ k-1 by omega)
  have h' := Nat.mul_le_mul_left (k-1) (show 1 ≤ card H from hh)
  rw [Nat.one_mul] at h
  rw [Nat.mul_one] at h'
  omega

/-- Add one permanently assigned pigeon per hole. At most one of the
new pigeons can be in any collision. This costs at most one extra bit. -/
theorem Cost.succ (hc : Cost k b R) (hk : 2 ≤ k) : Cost (k+1) (b+1) R := by
  classical
  obtain ⟨P,H,p,h,c,π,hH,hP,hb,hd,ha⟩ := hc
  obtain ⟨hPH,hkP⟩ := enough hk hP hH
  let σ : P ⊕ H → Protocol X Y H := Sum.elim π Protocol.output
  refine ⟨P ⊕ H,H,inferInstance,h,c,σ,hH,?_,?_,?_,?_⟩
  · rw [Fintype.card_sum, hP, Nat.add_sub_cancel,
        show k * card H = (k-1)*card H + card H by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ k by omega)]]
    omega
  · rw [Fintype.card_sum, Nat.pow_succ, Nat.add_mul]
    have := Nat.mul_le_mul_right (2^c) hPH
    omega
  · intro i
    cases i with
    | inl i => exact hd i
    | inr j => exact Nat.zero_le c
  intro e he
  by_cases hx : ∃ x y, ∀ i j, (σ (e i)).run x y = (σ (e j)).run x y
  · obtain ⟨x,y,hxy⟩ := hx
    have hsel : ∃ s : Fin k ↪ Fin (k+1), ∀ i, ∃ p : P, e (s i) = Sum.inl p := by
      by_cases hnew : ∃ j h, e j = Sum.inr h
      · obtain ⟨j,d,hj⟩ := hnew
        refine ⟨j.succAboveEmb, fun i => ?_⟩
        cases hi : e (j.succAboveEmb i) with
        | inl p => exact ⟨p,rfl⟩
        | inr d' =>
          have hd' := hxy (j.succAboveEmb i) j
          rw [hi, hj] at hd'
          change d' = d at hd'
          subst d'
          exact (Fin.succAbove_ne j i (he (hi.trans hj.symm))).elim
      · refine ⟨Fin.castSuccEmb, fun i => ?_⟩
        cases hi : e (Fin.castSuccEmb i) with
        | inl p => exact ⟨p,rfl⟩
        | inr d => exact (hnew ⟨_,d,hi⟩).elim
    obtain ⟨s,hs⟩ := hsel
    choose u hu using hs
    have hu' : Function.Injective u := by
      intro i j hij
      exact s.injective (he ((hu i).trans ((congrArg Sum.inl hij).trans (hu j).symm)))
    obtain ⟨a,ha'⟩ := ha u hu'
    refine ⟨a, fun x' y' h' => ha' x' y' (fun i j => ?_)⟩
    have h'' := h' (s i) (s j)
    rw [hu i, hu j] at h''
    exact h''
  · obtain ⟨e'⟩ : Nonempty (Fin k ↪ P) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hkP)
    obtain ⟨a,_⟩ := ha e' e'.injective
    exact ⟨a,fun x y h => (hx ⟨x,y,h⟩).elim⟩

/-- The explicit family. The answer lists distinct indices of `k+1` equal words. -/
def Problem (k ℓ : ℕ) (x y : Raw (k * 2^ℓ + 1) ℓ)
    (w : Fin (k+1) ↪ Fin (k * 2^ℓ + 1)) : Prop :=
  ∀ i j, z x y (w i) = z x y (w j)

/-- The source image of one pigeon is computed by sending Alice's
`15*ℓ` bits and returning Bob's `ℓ` output bits. -/
private theorem sendImage {n ℓ : ℕ} (i : Fin n) :
    ∃ p : Protocol (Raw n ℓ) (Raw n ℓ) (BitString ℓ), p.depth ≤ 16*ℓ ∧
      ∀ x y, p.run x y = z x y i := by
  let e : (Fin ℓ → Symbol) ≃ BitString (15*ℓ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, BitString.card, pow_mul]
    apply congrArg (fun n : ℕ => n^ℓ)
    unfold Symbol
    rw [Fintype.card_prod, BitString.card, Fintype.card_bool, ← pow_succ])
  let msg (a : BitString (15*ℓ)) (y : Raw n ℓ) : BitString ℓ :=
    fun j => Cslib.Communication.Conical.maskedIP (e.symm a j) (y i j)
  refine ⟨Protocol.aliceSend (15*ℓ) (fun x => e (x i)) (fun a =>
    Protocol.bobSend ℓ (msg a) Protocol.output), ?_, ?_⟩
  · rw [show 16*ℓ = 15*ℓ + (ℓ+0) by omega]
    exact Protocol.depth_aliceSend_le fun _ =>
      Protocol.depth_bobSend_le fun _ => le_rfl
  · intro x y
    simp only [Protocol.run_aliceSend, Protocol.run_bobSend, Protocol.run_output, msg,
      Equiv.symm_apply_apply]
    rfl

/-- A direct upper bound at the larger arity. -/
theorem upper (k ℓ : ℕ) : Cost (k+1) (k+17*ℓ) (Problem k ℓ) := by
  let n := k * 2^ℓ + 1
  choose π hπ hπ' using fun i : Fin n => sendImage (ℓ := ℓ) i
  refine ⟨Fin n, BitString ℓ, inferInstance, inferInstance, 16*ℓ, π, ?_, ?_, ?_, hπ, ?_⟩
  · rw [BitString.card]; exact Nat.two_pow_pos _
  · rw [Fintype.card_fin, BitString.card, Nat.add_sub_cancel]
  · rw [Fintype.card_fin, show k + 17*ℓ = k + ℓ + 16*ℓ by omega, pow_add, pow_add]
    have h : k+1 ≤ 2^k := Nat.lt_two_pow_self
    have hh := Nat.mul_le_mul_right (2^ℓ) h
    rw [Nat.add_mul, Nat.one_mul] at hh
    have := Nat.two_pow_pos ℓ
    exact Nat.mul_le_mul_right _ (by unfold n; omega)
  · intro e he
    refine ⟨⟨e,he⟩, fun x y h i j => ?_⟩
    exact (hπ' (e i) x y).symm.trans ((h i j).trans (hπ' (e j) x y))

end Collision
