module

public import Lifting.Collision.Word
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# An exceptional set of rows for collision labels

The mask of a source word is uniquely recoverable from its payload and
its image at a fixed Bob input. For each exposed source choose a partner.
At least half can use partners earlier in the same total order (either
the natural order or its reverse). Removing all their masks is an
injective encoding, even though the Bob input can vary by source.
This proves the single-tuple estimate without stochastic conditioning.
-/

public section

namespace Collision

open Finset

variable {n ℓ : ℕ}

private theorem mask_recover {v v' w : Symbol} (h : v.1 = v'.1)
    (hz : Cslib.Communication.Conical.maskedIP v w =
      Cslib.Communication.Conical.maskedIP v' w) :
    v = v' := by
  unfold Cslib.Communication.Conical.maskedIP at hz
  rw [h] at hz
  exact Prod.ext h (Bool.xor_left_inj.mp (Bool.xor_right_inj.mp hz))

/-- A set of rows admitting triangular recovery of the masks on `s` has
density at most `2 ^ (-(ℓ * s.card))`. -/
private theorem triangle_card (T : Finset (Raw n ℓ)) (s : Finset (Fin n))
    (ρ : Fin n → ℕ)
    (hs : ∀ b ∈ s, ∃ c, ρ c < ρ b ∧ ∃ y : Raw n ℓ, ∀ x ∈ T, z x y b = z x y c) :
    T.card * 2^(ℓ * s.card) ≤ Fintype.card (Raw n ℓ) := by
  let enc : T × (s → Fin ℓ → Bool) → Raw n ℓ := fun p b j =>
    if hb : b ∈ s then ((p.1.val b j).1, p.2 ⟨b,hb⟩ j) else p.1.val b j
  have hi : Function.Injective enc := by
    intro p q hpq
    have he (b : Fin n) (j : Fin ℓ) := congrFun (congrFun hpq b) j
    have step (b : Fin n) (ih : ∀ c, ρ c < ρ b → p.1.val c = q.1.val c) :
        p.1.val b = q.1.val b := by
      by_cases hb : b ∈ s
      · obtain ⟨c,hc,y,hy⟩ := hs b hb
        have hzb : z p.1.val y b = z q.1.val y b := by
          rw [hy _ p.1.property, hy _ q.1.property]
          unfold z
          rw [ih c hc]
        funext j
        refine mask_recover ?_ (congrFun hzb j)
        have h := he b j
        simp only [enc, dite_eq_left hb] at h
        exact (Prod.mk.inj h).1
      · funext j
        simpa only [enc, dite_eq_right hb] using he b j
    have hfirst : p.1 = q.1 := by
      apply Subtype.ext
      funext b
      exact (measure ρ).wf.induction b step
    apply Prod.ext hfirst
    funext b j
    have h := he b.val j
    simp only [enc, dite_eq_left b.property] at h
    exact (Prod.mk.inj h).2
  have hle := Fintype.card_le_of_injective enc hi
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, ← pow_mul] using hle

/-- If each of at least `2*r` different sources has a fixed collision partner
on `T`, then at least `r` mask words can be omitted. -/
theorem exposed_card (T : Finset (Raw n ℓ)) (L : Finset (Fin n)) {r : ℕ}
    (hr : 2*r ≤ L.card)
    (hL : ∀ b ∈ L, ∃ c, b ≠ c ∧ ∃ y : Raw n ℓ, ∀ x ∈ T, z x y b = z x y c) :
    T.card * 2^(ℓ * r) ≤ Fintype.card (Raw n ℓ) := by
  classical
  let S (ρ : Fin n → ℕ) := L.filter (fun b =>
    ∃ c, ρ c < ρ b ∧ ∃ y : Raw n ℓ, ∀ x ∈ T, z x y b = z x y c)
  have hhalf : ∃ ρ, r ≤ (S ρ).card := by
    let f (b : Fin n) := b.val
    let g (b : Fin n) := n - b.val
    have hsub : L ⊆ S f ∪ S g := by
      intro b hb
      obtain ⟨c,hc,y,hy⟩ := hL b hb
      apply mem_union.mpr
      by_cases h : c.val < b.val
      · exact Or.inl (mem_filter.mpr ⟨hb,c,h,y,hy⟩)
      · have h' : g c < g b := by unfold g; omega
        exact Or.inr (mem_filter.mpr ⟨hb,c,h',y,hy⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    by_cases h : r ≤ (S f).card
    · exact ⟨f,h⟩
    · exact ⟨g,by omega⟩
  obtain ⟨ρ,hρ⟩ := hhalf
  have H := triangle_card T (S ρ) ρ (fun _ hb => (mem_filter.mp hb).2)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left ℓ hρ))).trans H

/-- One exceptional set controls all subfamilies of all good rows.
There are at most `2 ^ (a * t)` tuples. If `ℓ * r ≥ a*t + d`, the
exceptional set has density at most `2 ^ (-d)`. -/
theorem badRows {I : Type} [Fintype I] {k n ℓ t r a d : ℕ}
    (U : Raw n ℓ → Finset I) (E : (Fin k → I) → Finset (Fin n))
    (hE : ∀ e b, b ∈ E e → ∃ c : Fin n, b ≠ c ∧ ∃ y : Raw n ℓ, ∀ x,
      (∀ j, e j ∈ U x) → z x y b = z x y c)
    (hI : Fintype.card I ≤ 2^a) (hr : a*t+d ≤ ℓ*r) :
    ∃ bad : Finset (Raw n ℓ), bad.card * 2^d ≤ Fintype.card (Raw n ℓ) ∧
    ∀ x, x ∉ bad → ∀ v : Fin t → I, (∀ i, v i ∈ U x) →
      (Finset.univ.biUnion fun e : Fin k → Fin t => E (v ∘ e)).card ≤ 2*r := by
  classical
  let L (v : Fin t → I) := univ.biUnion fun e : Fin k → Fin t => E (v ∘ e)
  let T (v : Fin t → I) := univ.filter fun x : Raw n ℓ =>
    (∀ i, v i ∈ U x) ∧ 2*r < (L v).card
  have hT (v : Fin t → I) : (T v).card * 2^(a*t+d) ≤ Fintype.card (Raw n ℓ) := by
    by_cases hv : 2*r < (L v).card
    · refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)).trans
        (exposed_card (T v) (L v) hv.le ?_)
      intro b hb
      obtain ⟨e,_,hbe⟩ := mem_biUnion.mp hb
      obtain ⟨c,hc,y,hy⟩ := hE _ b hbe
      exact ⟨c,hc,y,fun x hx => hy x (fun j => (mem_filter.mp hx).2.1 (e j))⟩
    · have hempty : T v = ∅ := by
        ext x
        simp [T, hv]
      simp [hempty]
  refine ⟨univ.biUnion T, ?_, ?_⟩
  · have hcount : Fintype.card (Fin t → I) ≤ 2^(a*t) := by
      rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
      exact Nat.pow_le_pow_left hI t
    apply Nat.le_of_mul_le_mul_left _ (by exact Nat.two_pow_pos (a*t))
    calc
      2^(a*t) * ((univ.biUnion T).card * 2^d)
          = (univ.biUnion T).card * 2^(a*t+d) := by
            rw [pow_add, Nat.mul_left_comm]
      _ ≤ (∑ v, (T v).card) * 2^(a*t+d) :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ v, (T v).card * 2^(a*t+d) := Finset.sum_mul _ _ _
      _ ≤ ∑ _v : Fin t → I, Fintype.card (Raw n ℓ) :=
        Finset.sum_le_sum (fun v _ => hT v)
      _ = Fintype.card (Fin t → I) * Fintype.card (Raw n ℓ) := by
        rw [Finset.sum_const, Finset.card_univ]; rfl
      _ ≤ 2^(a*t) * Fintype.card (Raw n ℓ) := Nat.mul_le_mul_right _ hcount
  · intro x hx v hv
    exact le_of_not_gt fun h =>
      hx (mem_biUnion.mpr ⟨v,mem_univ v,mem_filter.mpr ⟨mem_univ x,hv,h⟩⟩)

/-- Reindex a sample by a grid. Varying a single selected column per
row yields a family of label sets with a common small union. -/
theorem exposed_grid {I B : Type} [DecidableEq B] {k t r : ℕ}
    {U₀ U : Finset I} {E : (Fin k → I) → Finset B}
    (h : ∀ v : Fin (k*t) → I, (∀ i, v i ∈ U₀) →
      (univ.biUnion fun e : Fin k → Fin (k*t) => E (v ∘ e)).card ≤ r)
    (hU : U ⊆ U₀) (w : Fin k → Fin t → U) :
    ∃ S : Finset B, S.card ≤ r ∧
      ∀ i : Fin k → Fin t, E (fun a => (w a (i a)).val) ⊆ S := by
  let v (j : Fin (k*t)) := (w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).val
  refine ⟨_, h v (fun j => hU (w _ _).property), ?_⟩
  intro i b hb
  refine mem_biUnion.mpr ⟨fun a => finProdFinEquiv (a,i a), mem_univ _, ?_⟩
  simpa only [Function.comp_def, v, Equiv.symm_apply_apply] using hb

end Collision
