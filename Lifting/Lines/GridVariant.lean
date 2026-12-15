/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.Grid
public import Lifting.Lines.Transfer
import Lifting.Lines.Proposal
import Mathlib.Data.Fintype.Option

/-!
# Changing the endpoint convention and the pointer alphabet

The selector may be asked to name the predecessor of a sink instead of the
sink. We prove the same bound under both conventions. Allowing a pointer
to name any position in the next or previous layer preserves the bound
because the disjointness proof operates on entire fields.
-/

@[expose] public section

namespace Cslib.Communication.Lifting.Lines.Grid.Variant

open Finset

variable {L : ℕ}

/-- Grid outputs for the given validated edge relation. A nontrivial path
can be reported by its sink (false) or by the predecessor of its sink (true). -/
def answer (prior : Bool) (E : Vertex L → Vertex L → Prop) (a : Vertex L) : Prop :=
  (a = start L ∧ ¬ ∃ w, E a w) ∨
  (a ≠ start L ∧ (∃ w, E a w) ∧ ¬ ∃ v, E v a) ∨
  (∃ u v, E u v ∧ (¬ ∃ w, E v w) ∧ a = if prior then u else v)

/-- Reporting the sink itself recovers the original grid relation. -/
theorem answer_sink (z : Coord L → Bool) (a : Vertex L) :
    answer false (edge z) a ↔ relation z a := by
  constructor
  · rintro (h | ⟨ha, ho, hi⟩ | ⟨u, v, huv, hs, heq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ha, fun h => (hi h).elim, fun h => (h ho).elim⟩
    · rw [heq]
      change relation z v
      by_cases h : v = start L
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr ⟨h, fun _ => hs, fun _ => ⟨u, huv⟩⟩
  · rintro (h | ⟨ha, h⟩)
    · exact Or.inl h
    · by_cases ho : ∃ w, edge z a w
      · exact Or.inr (Or.inl ⟨ha, ho, fun hi => h.mp hi ho⟩)
      · obtain ⟨u, hu⟩ := h.mpr ho
        exact Or.inr (Or.inr ⟨u, a, hu, ho, rfl⟩)

/-- The source can always be followed to a solution. -/
theorem total (prior : Bool) (E : Vertex L → Vertex L → Prop)
    (hE : ∀ u v, E u v → u.1.val < v.1.val) : ∃ a, answer prior E a := by
  suffices ∀ n v, L + 1 ≤ v.1.val + n → (v = start L ∨ ∃ u, E u v) →
      ∃ a, answer prior E a from this (L+1) (start L) (Nat.le_add_left _ _) (Or.inl rfl)
  intro n
  induction n with
  | zero =>
    intro v hv h
    have hstop : ¬ ∃ w, E v w := by
      rintro ⟨w, hw⟩
      have := hE v w hw
      omega
    rcases h with hs | ⟨u, hu⟩
    · exact ⟨v, Or.inl ⟨hs, hstop⟩⟩
    · exact ⟨_, Or.inr (Or.inr ⟨u, v, hu, hstop, rfl⟩)⟩
  | succ n ih =>
    intro v hv h
    by_cases hstop : ∃ w, E v w
    · obtain ⟨w, hw⟩ := hstop
      have := hE v w hw
      exact ih w (by omega) (Or.inr ⟨v, hw⟩)
    rcases h with hs | ⟨u, hu⟩
    · exact ⟨v, Or.inl ⟨hs, hstop⟩⟩
    · exact ⟨_, Or.inr (Or.inr ⟨u, v, hu, hstop, rfl⟩)⟩

/-- The final step is straight, so the two reportable vertices have the same position. -/
private def endpoint (prior : Bool) (b : Fin L → Bool) : Vertex L :=
  (if prior then ⟨L, by omega⟩ else Fin.last (L+1), position b (L+1))

private theorem forced (prior : Bool) (b : Fin L → Bool) (a : Vertex L)
    (h : answer prior (edge (path b)) a) : a = endpoint prior b := by
  have hne : sink b ≠ start L := by
    intro h
    have e : L+1 = 0 := congrArg (fun v : Vertex L => v.1.val) h
    omega
  rcases h with h | ⟨ha, ho, hi⟩ | ⟨u, v, huv, hs, rfl⟩
  · exact (hne (((critical b a).mp (Or.inl h)).symm.trans h.1)).elim
  · have hr : relation (path b) a :=
      Or.inr ⟨ha, fun h => (hi h).elim, fun h => (h ho).elim⟩
    have e := (critical b a).mp hr
    obtain ⟨w, hw⟩ := ho
    have hk := hw.1
    rw [e] at hk
    simp [sink] at hk
  · have hv : v = sink b := by
      apply (critical b v).mp
      by_cases he : v = start L
      · exact Or.inl ⟨he, hs⟩
      · exact Or.inr ⟨he, fun _ => hs, fun _ => ⟨u, huv⟩⟩
    have hu : u.1.val = L := by
      have e : L+1 = min (u.1.val+1) (L+1) :=
        congrArg (fun x : Vertex L => x.1.val) (hv.symm.trans huv.2.2.1)
      have := huv.1
      omega
    have hu₂ : u.2 = position b (L+1) := by
      have e : u.2 = position b u.1.val ∧ u.1.val ≤ L := by
        simpa [path] using huv.2.1
      simpa [position, choice, shift, hu] using e.1
    cases prior
    · exact hv
    · exact Prod.ext (Fin.ext hu) hu₂

private theorem endpoint_ne (prior : Bool) (b : Fin L → Bool) (i : Fin L) :
    endpoint prior b ≠ endpoint prior (flip b i) := by
  intro h
  have e : position b (L+1) = position (flip b i) (L+1) := congrArg Prod.snd h
  exact sink_ne b i (Prod.ext rfl e)

/-- The proof works with any local recoding of the two bits of each pointer.
The recoding must preserve retained edges on critical inputs. -/
private theorem recode {ι : Type}
    (prior : Bool) (E : (ι → Bool) → Vertex L → Vertex L → Prop)
    (enc : (Coord L → Bool) → ι → Bool)
    (valid : ∀ b : Fin L → Bool, E (enc (path b)) = edge (path b))
    (locality : ∀ c, ∃ v d, ∀ x y, (∀ a, x (v,d,a) = y (v,d,a)) → enc x c = enc y c) :
    CbsAtLeast (fun z => answer prior (E z)) ((L+1)/2) := by
  rw [CbsAtLeast]
  intro f hf
  have sol (b : Fin L → Bool) : ∀ a, answer prior (E (enc (path b))) a →
      a = endpoint prior b := by
    rw [valid b]
    exact forced prior b
  have hf' (b : Fin L → Bool) : f (enc (path b)) = endpoint prior b := sol b _ (hf _)
  let bad (b : Fin L → Bool) (i : Fin L) := f (enc (other b i)) ≠ f (enc (path b))
  have hb (b : Fin L → Bool) (i : Fin L) : bad b i ∨ bad (flip b i) i := by
    unfold bad
    rw [other_flip, hf', hf']
    by_cases h : f (enc (other b i)) = endpoint prior b
    · exact Or.inr (fun e => endpoint_ne prior b i (h.symm.trans e))
    · exact Or.inl h
  let turn : (Fin L → Bool) × (Fin L × Unit) → (Fin L → Bool) × (Fin L × Unit) :=
    fun p => (flip p.1 p.2.1, p.2)
  have hi : Function.Involutive turn := by
    rintro ⟨b, i, u⟩
    simp [turn, flip_flip]
  classical
  obtain ⟨b, hcount⟩ := proposal_count 1 (fun _ _ => True) turn hi (by simp)
    bad (fun b u _ => hb b u.1)
  refine cbs_of_finset _ f (enc (path b)) (fun i => enc (other b i)) (univ.filter (bad b))
    ?_ (fun _ h => (mem_filter.mp h).2) ?_ ?_
  · intro a
    exact ⟨fun h => (sol b _ h).trans (hf' b).symm, fun h => h.symm ▸ hf _⟩
  · intro i _ j _ hij c h₁ h₂
    obtain ⟨v, d, hc⟩ := locality c
    apply h₂
    apply hc
    intro a
    by_contra h
    exact h₁ (hc _ _ (fun a' => fields_disjoint b hij.symm v d a a' h))
  · rw [Fintype.card_fin] at hcount
    omega

theorem narrow_total (prior : Bool) (z : Coord L → Bool) :
    ∃ a, answer prior (edge z) a := by
  exact total prior _ fun _ _ h => by rw [potential h]; exact Nat.lt_succ_self _

theorem narrow_cbs (L : ℕ) (prior : Bool) :
    CbsAtLeast (fun z : Coord L → Bool => answer prior (edge z)) ((L+1)/2) :=
  recode prior edge id (fun _ => rfl)
    (fun c => ⟨c.1, c.2.1, fun _ _ h => h c.2.2⟩)

open Cslib.Logic.PL.StabbingPlanes

theorem narrow_real (L : ℕ) (prior : Bool)
    (p : RealProtocol (Coord L → Fin 16) (Coord L → BalancedTable (Fin 16)) (Vertex L))
    (hp : ∀ x y, answer prior (edge (fun i => decide (x i ∈ (y i).val))) (p.run x y)) :
    (L+1)/2 ≤ 288 * 50672 * p.depth :=
  real_of_cbs (narrow_cbs L prior) p hp

/-- A field may name any position or contain a null pointer. The decoder
can treat surplus bit strings arbitrarily. -/
structure Code (L t : ℕ) where
  encode : Option (Pos L) → Fin t → Bool
  decode : (Fin t → Bool) → Option (Pos L)
  inv : Function.LeftInverse decode encode

variable {t : ℕ}

theorem exists_code (h : 2 * L + 2 ≤ 2 ^ t) : Nonempty (Code L t) := by
  obtain ⟨e⟩ : Nonempty (Option (Pos L) ↪ (Fin t → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simp [Pos, ZMod.card]; omega)
  exact ⟨e, Function.invFun e, Function.leftInverse_invFun e.injective⟩

abbrev WideCoord (L t : ℕ) := Vertex L × Bool × Fin t

def read (D : Code L t) (z : WideCoord L t → Bool) (v : Vertex L) (d : Bool) :=
  D.decode (fun a => z (v, d, a))

/-- Any mutually named pair in adjacent layers constitutes an edge. -/
def wideEdge (D : Code L t) (z : WideCoord L t → Bool) (v w : Vertex L) :=
  w.1.val = v.1.val + 1 ∧ read D z v true = some w.2 ∧ read D z w false = some v.2

theorem wide_total (D : Code L t) (prior : Bool) (z : WideCoord L t → Bool) :
    ∃ a, answer prior (wideEdge D z) a :=
  total prior _ (fun _ _ h => by have := h.1; omega)

/-- Convert one narrow field to the absolute address it names. -/
private def pointer (x : Coord L → Bool) (v : Vertex L) (d : Bool) : Option (Pos L) :=
  let k := departure v.1.val d
  let b := x (v, d, true)
  if x (v, d, false) = true ∧ (k = L → b = false) then
    some (if d then v.2 + shift k b else v.2 - shift k b)
  else none

private def encode (D : Code L t) (z : Coord L → Bool) (c : WideCoord L t) :=
  D.encode (pointer z c.1 c.2.1) c.2.2

private theorem read_encode (D : Code L t) (z : Coord L → Bool) (v : Vertex L) (d : Bool) :
    read D (encode D z) v d = pointer z v d := D.inv (pointer z v d)

private theorem shift_injective {k : ℕ} (h : k < L) : Function.Injective (shift (L := L) k) := by
  have hc : ((k + 1 : ℕ) : Pos L).val = k + 1 := ZMod.val_natCast_of_lt (by omega)
  have hn : ((k + 1 : ℕ) : Pos L) ≠ 0 := by
    intro e
    rw [e, ZMod.val_zero] at hc
    omega
  intro b₁ b₂
  cases b₁ <;> cases b₂ <;> intro he
  · rfl
  · exact (hn he.symm).elim
  · exact (hn he).elim
  · rfl

private theorem out_pointer (z : Coord L → Bool) (v : Vertex L) (x : Pos L) :
    pointer z v true = some x ↔
      (z (v,true,false) = true ∧ (v.1.val = L → z (v,true,true) = false)) ∧
      v.2 + shift v.1.val (z (v,true,true)) = x := by
  simp [pointer, departure]

private theorem in_pointer (z : Coord L → Bool) (v : Vertex L) (x : Pos L) :
    pointer z v false = some x ↔
      (z (v,false,false) = true ∧ (v.1.val - 1 = L → z (v,false,true) = false)) ∧
      v.2 - shift (v.1.val - 1) (z (v,false,true)) = x := by
  simp [pointer, departure]

private theorem valid (D : Code L t) (z : Coord L → Bool) :
    wideEdge D (encode D z) = edge z := by
  funext v w
  apply propext
  simp only [wideEdge, read_encode, out_pointer, in_pointer]
  constructor
  · rintro ⟨hw, ⟨⟨ho, hlast⟩, hx⟩, ⟨hi, hlast'⟩, hy⟩
    have hu : w.1.val - 1 = v.1.val := by omega
    rw [hu] at hy hlast'
    refine ⟨by omega, ho, Prod.ext (Fin.ext ?_) hx.symm, hi, ?_, hlast⟩
    · change w.1.val = min (v.1.val+1) (L+1)
      omega
    by_cases he : v.1.val = L
    · exact (hlast' he).trans (hlast he).symm
    exact shift_injective (L := L) (by omega) (add_left_cancel
      ((sub_eq_iff_eq_add.mp hy).symm.trans hx.symm))
  · rintro ⟨hv, ho, hw, hi, hs, hlast⟩
    have he : w.1.val = v.1.val + 1 := by
      rw [hw]
      change min (v.1.val+1) (L+1) = _
      omega
    have hx : w.2 = v.2 + shift v.1.val (z (v,true,true)) := congrArg Prod.snd hw
    rw [he, Nat.add_sub_cancel, hs]
    exact ⟨rfl, ⟨⟨ho, hlast⟩, hx.symm⟩, ⟨hi, hlast⟩, sub_eq_iff_eq_add.mpr hx⟩

theorem wide_cbs (D : Code L t) (prior : Bool) :
    CbsAtLeast (fun z => answer prior (wideEdge D z)) ((L+1)/2) := by
  refine recode prior (wideEdge D) (encode D) (fun _ => valid D _) ?_
  rintro ⟨v, d, j⟩
  refine ⟨v, d, fun x y h => ?_⟩
  simp only [encode, pointer, h]

theorem wide_real (D : Code L t) (prior : Bool)
    (p : RealProtocol (WideCoord L t → Fin 16) (WideCoord L t → BalancedTable (Fin 16)) (Vertex L))
    (hp : ∀ x y, answer prior (wideEdge D (fun i => decide (x i ∈ (y i).val))) (p.run x y)) :
    (L+1)/2 ≤ 288 * 50672 * p.depth :=
  real_of_cbs (wide_cbs D prior) p hp

end Cslib.Communication.Lifting.Lines.Grid.Variant
