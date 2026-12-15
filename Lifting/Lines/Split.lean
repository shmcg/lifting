/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.EOL
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Replacing a high-degree End of Line host by a degree-three host

Replace every vertex by a central vertex and two chains of ports, one
outgoing and one incoming. A selected edge uses the prefix of each
respective chain through its own port. Unused ports carry loops.
The construction is local separately on the two sides, so changing
disjoint sets of outgoing and incoming fields still changes disjoint bits.
-/

public section

namespace Cslib.Communication.Lifting.Lines.Split

open Finset

/-- Each port has a vertex, a direction (true for outgoing), and a position. -/
abbrev Arm (V : Type) (D : ℕ) := V × Bool × Fin D

/-- Original vertices and their ports. -/
abbrev Node (V : Type) (D : ℕ) := V ⊕ Arm V D

/-- Original edges, plus a chain link (true) and a loop (false) at each port. -/
abbrev Wire (E V : Type) (D : ℕ) := E ⊕ (Arm V D × Bool)

theorem card_node (V : Type) [Fintype V] (D : ℕ) :
    Fintype.card (Node V D) = Fintype.card V * (1 + 2 * D) := by
  simp [Node, Arm, Fintype.card_prod, Nat.mul_add]

theorem card_wire (E V : Type) [Fintype E] [Fintype V] (D : ℕ) :
    Fintype.card (Wire E V D) = Fintype.card E + Fintype.card V * (4 * D) := by
  simp only [Wire, Arm, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Nat.mul_assoc]
  rw [Nat.mul_comm D 2, ← Nat.mul_assoc 2 2 D]

private theorem one_of_three (i j k : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) (hk : k ≤ 1)
    (ex : 0 < k ↔ ¬(0 < i ∨ 0 < j)) (mutex : 0 < i → 0 < j → False) :
    i + (j + k) = 1 := by
  by_cases hp : 0 < i
  · have hj₀ : ¬ 0 < j := mutex hp
    have hk₀ : ¬ 0 < k := fun hk => ex.mp hk (Or.inl hp)
    omega
  by_cases hq : 0 < j
  · have hk₀ : ¬ 0 < k := fun hk => ex.mp hk (Or.inr hq)
    omega
  have hk₁ := ex.mpr (fun h => h.elim hp hq)
  omega

variable {E V : Type} {D : ℕ}

/-- The vertex immediately closer to the center. -/
def anchor (a : Arm V D) : Node V D :=
  if h : a.2.2.val = 0 then .inl a.1
  else .inr (a.1, a.2.1, ⟨a.2.2.val - 1, by omega⟩)

/-- Source (`b=true`) or destination (`b=false`) of the chain link at a port. -/
def link (b : Bool) (a : Arm V D) : Node V D :=
  if a.2.1 = b then anchor a else .inr a

/-- One endpoint of every edge of the new host. For source use the original
source function and its port numbering, and similarly for destination. -/
def endpoint (b : Bool) (f : E → V) (p : E → Fin D) : Wire E V D → Node V D
  | .inl e => .inr (f e, b, p e)
  | .inr (a, true) => link b a
  | .inr (a, false) => .inr a

private theorem link_inl (b : Bool) (a : Arm V D) (v : V) :
    link b a = .inl v ↔ a.1 = v ∧ a.2.1 = b ∧ a.2.2.val = 0 := by
  unfold link anchor
  split_ifs <;> simp_all

private theorem link_inr (b : Bool) (a t : Arm V D) :
    link b a = .inr t ↔
      (t.2.1 ≠ b ∧ a = t) ∨
      (t.2.1 = b ∧ a.1 = t.1 ∧ a.2.1 = b ∧ a.2.2.val = t.2.2.val + 1) := by
  rcases a with ⟨v, d, i⟩
  rcases t with ⟨w, c, j⟩
  simp only [link, anchor]
  split_ifs <;> simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] <;>
    grind

private theorem link_injective (b : Bool) : Function.Injective (link (V := V) (D := D) b) := by
  intro a t h
  cases hw : link b t with
  | inl v =>
    obtain ⟨ha, hd, hi⟩ := (link_inl b a v).mp (h.trans hw)
    obtain ⟨ht, he, hj⟩ := (link_inl b t v).mp hw
    exact Prod.ext (ha.trans ht.symm) (Prod.ext (hd.trans he.symm) (Fin.ext (hi.trans hj.symm)))
  | inr u =>
    have ha := (link_inr b a u).mp (h.trans hw)
    have ht := (link_inr b t u).mp hw
    rcases ha with ⟨hne, rfl⟩ | ⟨he, hv, hd, hi⟩
    · exact (ht.resolve_right (fun h' => hne h'.1)).2.symm
    · obtain ⟨_, hw, he', hj⟩ := ht.resolve_left (fun h' => h'.1 he)
      exact Prod.ext (hv.trans hw.symm) (Prod.ext (hd.trans he'.symm) (Fin.ext (hi.trans hj.symm)))

private def used (f : Bool → E → V) (p : Bool → E → Fin D) (z : E → Bool) (a : Arm V D) : Prop :=
  ∃ e, z e = true ∧ f a.2.1 e = a.1 ∧ a.2.2.val ≤ (p a.2.1 e).val

open scoped Classical in
private noncomputable def encode (f : Bool → E → V) (p : Bool → E → Fin D) (z : E → Bool) :
    Wire E V D → Bool
  | .inl e => z e
  | .inr (a, t) => if used f p z a then t else !t

/-- Route each selected edge through its two chains. -/
noncomputable def route (src dst : E → V) (outPort inPort : E → Fin D) (z : E → Bool) :
    Wire E V D → Bool :=
  encode (fun b => if b then src else dst) (fun b => if b then outPort else inPort) z

variable [Fintype E] [DecidableEq V]

private theorem pos (f : E → V) (z : E → Bool) (v : V) :
    0 < eolDeg f z v ↔ ∃ e, z e = true ∧ f e = v := by
  simp [eolDeg, Finset.card_pos, Finset.Nonempty]

private theorem unique (f : E → V) (z : E → Bool) (v : V) (h : eolDeg f z v ≤ 1)
    {e e' : E} (he : z e = true) (hf : f e = v) (he' : z e' = true) (hf' : f e' = v) : e = e' :=
  card_le_one.mp h e (mem_filter.mpr ⟨mem_univ _, he, hf⟩)
    e' (mem_filter.mpr ⟨mem_univ _, he', hf'⟩)

private theorem bound (f : E → V) (z : E → Bool) (v : V) (hf : Function.Injective f) :
    eolDeg f z v ≤ 1 := by
  apply card_le_one.mpr
  intro e he e' he'
  exact hf (((mem_filter.mp he).2.2).trans (mem_filter.mp he').2.2.symm)

variable [Fintype V]

private theorem decomp (b : Bool) (f : E → V) (p : E → Fin D)
    (r : Wire E V D → Bool) (v : Node V D) :
    eolDeg (endpoint b f p) r v =
      eolDeg (fun e => Sum.inr (f e, b, p e)) (fun e => r (.inl e)) v +
      (eolDeg (link b) (fun a => r (.inr (a, true))) v +
       eolDeg Sum.inr (fun a => r (.inr (a, false))) v) := by
  unfold eolDeg
  rw [card_filter, Fintype.sum_sum_type]
  simp only [card_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_add_distrib, endpoint]
  rfl

/-- Each endpoint has at most one incident original edge, chain link, and loop. -/
theorem degree (b : Bool) (f : E → V) (p : E → Fin D)
    (hp : ∀ e e', f e = f e' → p e = p e' → e = e') (v : Node V D) :
    eolDeg (endpoint b f p) (fun _ => true) v ≤ 3 := by
  rw [decomp]
  refine Nat.add_le_add (b := 1) (d := 2) (bound _ _ _ ?_)
    (Nat.add_le_add (bound _ _ _ (link_injective b)) (bound _ _ _ Sum.inr_injective))
  intro e e' h
  simp only [Sum.inr.injEq, Prod.mk.injEq] at h
  exact hp e e' h.1 h.2.2

omit [Fintype E] [DecidableEq V] [Fintype V] in
private theorem link_selected (f : Bool → E → V) (p : Bool → E → Fin D)
    (z : E → Bool) (a : Arm V D) :
    encode f p z (.inr (a, true)) = true ↔ used f p z a := by
  simp [encode]

omit [Fintype E] [DecidableEq V] [Fintype V] in
private theorem loop_selected (f : Bool → E → V) (p : Bool → E → Fin D)
    (z : E → Bool) (a : Arm V D) :
    encode f p z (.inr (a, false)) = true ↔ ¬used f p z a := by
  simp [encode]

private theorem center_degree (f : Bool → E → V) (p : Bool → E → Fin D)
    (z : E → Bool) (b : Bool) (hf : ∀ v, eolDeg (f b) z v ≤ 1) (v : V) :
    eolDeg (endpoint b (f b) (p b)) (encode f p z) (.inl v) = eolDeg (f b) z v := by
  rw [decomp]
  have he : ¬0 < eolDeg (fun e => Sum.inr (f b e, b, p b e)) z (Sum.inl v) := by
    simp [pos]
  have hl : ¬0 < eolDeg Sum.inr (fun a => encode f p z (.inr (a, false))) (Sum.inl v) := by
    simp [pos]
  have hlk := bound _ (fun a => encode f p z (.inr (a, true))) (Sum.inl v) (link_injective b)
  have hh : 0 < eolDeg (link b) (fun a => encode f p z (.inr (a, true))) (Sum.inl v) ↔
      0 < eolDeg (f b) z v := by
    rw [pos, pos]
    constructor
    · rintro ⟨a, ha, hk⟩
      obtain ⟨hv, hd, _⟩ := (link_inl b a v).mp hk
      obtain ⟨e, hz, hfe, _⟩ := (link_selected f p z a).mp ha
      rw [hd] at hfe
      exact ⟨e, hz, hfe.trans hv⟩
    · rintro ⟨e, hz, hfe⟩
      have hD := (p b e).isLt
      let a : Arm V D := (v, b, ⟨0, by omega⟩)
      exact ⟨a, (link_selected f p z a).mpr ⟨e, hz, hfe, Nat.zero_le _⟩,
        (link_inl b a v).mpr ⟨rfl, rfl, rfl⟩⟩
  rw [show (fun e => encode f p z (.inl e)) = z from rfl]
  have := hf v
  omega

omit [Fintype E] [DecidableEq V] [Fintype V] in
private theorem used_iff (f : Bool → E → V) (p : Bool → E → Fin D)
    (z : E → Bool) (b : Bool) (t : Arm V D) :
    used f p z t ↔
      (∃ e, z e = true ∧ (f b e, b, p b e) = t) ∨
      (∃ a, used f p z a ∧ link b a = .inr t) := by
  constructor
  · intro ht
    by_cases hd : t.2.1 = b
    · obtain ⟨e, he, hv, hk⟩ := ht
      rw [hd] at hv hk
      rcases hk.eq_or_lt with heq | hgt
      · exact Or.inl ⟨e, he, Prod.ext hv (Prod.ext hd.symm (Fin.ext heq.symm))⟩
      · have hD := (p b e).isLt
        let a : Arm V D := (t.1, b, ⟨t.2.2.val + 1, by omega⟩)
        exact Or.inr ⟨a, ⟨e, he, hv, hgt⟩, (link_inr b a t).mpr (.inr ⟨hd, rfl, rfl, rfl⟩)⟩
    · exact Or.inr ⟨t, ht, (link_inr b t t).mpr (.inl ⟨hd, rfl⟩)⟩
  · rintro (⟨e, he, rfl⟩ | ⟨a, ha, hk⟩)
    · exact ⟨e, he, rfl, le_rfl⟩
    · rcases (link_inr b a t).mp hk with ⟨_, rfl⟩ | ⟨hd, hv, ha', hi⟩
      · exact ha
      · obtain ⟨e, he, hv', hk'⟩ := ha
        rw [ha'] at hv' hk'
        unfold used
        rw [hd]
        exact ⟨e, he, hv'.trans hv, by omega⟩

private theorem port_degree (f : Bool → E → V) (p : Bool → E → Fin D)
    (z : E → Bool) (b : Bool) (hf : ∀ v, eolDeg (f b) z v ≤ 1) (t : Arm V D) :
    eolDeg (endpoint b (f b) (p b)) (encode f p z) (.inr t) = 1 := by
  let r := encode f p z
  let g (e : E) : Node V D := .inr (f b e, b, p b e)
  let i := eolDeg g z (.inr t)
  let j := eolDeg (link b) (fun a => r (.inr (a, true))) (.inr t)
  let k := eolDeg (Sum.inr : Arm V D → Node V D) (fun a => r (.inr (a, false))) (Sum.inr t)
  rw [decomp]
  change i + (j + k) = 1
  have hi : i ≤ 1 := by
    apply card_le_one.mpr
    intro e he e' he'
    obtain ⟨he₁, he₂⟩ := (mem_filter.mp he).2
    obtain ⟨he'₁, he'₂⟩ := (mem_filter.mp he').2
    exact unique _ _ _ (hf t.1) he₁ (congrArg Prod.fst (Sum.inr.inj he₂))
      he'₁ (congrArg Prod.fst (Sum.inr.inj he'₂))
  have hj : j ≤ 1 := bound _ _ _ (link_injective b)
  have hk : k ≤ 1 := bound _ _ _ Sum.inr_injective
  have ei : 0 < i ↔ ∃ e, z e = true ∧ (f b e, b, p b e) = t := by simp [i, pos, g]
  have ej : 0 < j ↔ ∃ a, used f p z a ∧ link b a = .inr t := by
    simp only [j, pos, r, link_selected]
  have ek : 0 < k ↔ ¬used f p z t := by simp [k, pos, r, loop_selected]
  have either : used f p z t ↔ 0 < i ∨ 0 < j := by rw [ei, ej, used_iff f p z b t]
  have mutex : 0 < i → 0 < j → False := by
    intro hi' hj'
    obtain ⟨e, he, ht⟩ := ei.mp hi'
    obtain ⟨a, ha, ht'⟩ := ej.mp hj'
    subst t
    obtain ⟨_, hv, hd, hn⟩ := (link_inr b a _).mp ht' |>.resolve_left (fun h => h.1 rfl)
    obtain ⟨e', he', hv', hn'⟩ := ha
    rw [hd] at hv' hn'
    have heq := unique _ _ _ (hf (f b e)) he rfl he' (hv'.trans hv)
    subst e'
    change a.2.2.val = (p b e).val + 1 at hn
    omega
  have ex : 0 < k ↔ ¬(0 < i ∨ 0 < j) := ek.trans (not_congr either)
  exact one_of_three i j k hi hj hk ex mutex

/-- On partial matchings the new vertices have both degrees one. The centers
retain the original degrees, so the exact set of answers is preserved. -/
theorem correct (src dst : E → V) (outPort inPort : E → Fin D) (s : V) (z : E → Bool)
    (hs : ∀ v, eolDeg src z v ≤ 1) (ht : ∀ v, eolDeg dst z v ≤ 1) (v : Node V D) :
    eol (endpoint true src outPort) (endpoint false dst inPort) (.inl s)
      (route src dst outPort inPort z) v ↔ ∃ u, v = .inl u ∧ eol src dst s z u := by
  let f (b : Bool) := if b then src else dst
  let p (b : Bool) := if b then outPort else inPort
  change eol (endpoint true (f true) (p true)) (endpoint false (f false) (p false)) (.inl s)
    (encode f p z) v ↔ _
  cases v with
  | inl u =>
    rw [eol, center_degree f p z true hs, center_degree f p z false ht]
    simp [eol, f]
  | inr a =>
    rw [eol, port_degree f p z true hs, port_degree f p z false ht]
    simp

omit [Fintype E] [DecidableEq V] [Fintype V] in
private theorem local_change (f : Bool → E → V) (p : Bool → E → Fin D)
    (z z' : E → Bool) (a : Arm V D) (t : Bool)
    (h : encode f p z (.inr (a, t)) ≠ encode f p z' (.inr (a, t))) :
    ∃ e, z e ≠ z' e ∧ f a.2.1 e = a.1 := by
  by_contra! hsame
  have hu : used f p z a ↔ used f p z' a := by
    have equal (e : E) (he : f a.2.1 e = a.1) : z e = z' e := by
      by_contra hne
      exact hsame e hne he
    constructor
    · rintro ⟨e, he, hf, hp⟩
      exact ⟨e, (equal e hf).symm.trans he, hf, hp⟩
    · rintro ⟨e, he, hf, hp⟩
      exact ⟨e, (equal e hf).trans he, hf, hp⟩
  apply h
  by_cases hh : used f p z a
  · simp only [encode, ite_eq_left hh, ite_eq_left (hu.mp hh)]
  · simp only [encode, ite_eq_right hh, ite_eq_right (mt hu.mpr hh)]

omit [Fintype E] [DecidableEq V] [Fintype V] in
/-- Changes affecting disjoint source fields and disjoint destination fields
change disjoint bits in the expanded graph. -/
theorem disjoint (src dst : E → V) (outPort inPort : E → Fin D) (z z₁ z₂ : E → Bool)
    (hs : ∀ e e', z e ≠ z₁ e → z e' ≠ z₂ e' → src e ≠ src e')
    (ht : ∀ e e', z e ≠ z₁ e → z e' ≠ z₂ e' → dst e ≠ dst e') (a : Wire E V D) :
    route src dst outPort inPort z a ≠ route src dst outPort inPort z₁ a →
    route src dst outPort inPort z a ≠ route src dst outPort inPort z₂ a → False := by
  intro h₁ h₂
  cases a with
  | inl e => exact hs e e h₁ h₂ rfl
  | inr r =>
    rcases r with ⟨a, t⟩
    unfold route at h₁ h₂
    obtain ⟨e, h, he⟩ := local_change _ _ _ _ a t h₁
    obtain ⟨e', h', he'⟩ := local_change _ _ _ _ a t h₂
    have eq := he.trans he'.symm
    cases hd : a.2.1
    · exact ht e e' h h' (by simpa only [hd, Bool.false_eq_true, ite_false] using eq)
    · exact hs e e' h h' (by simpa only [hd, ite_true] using eq)

end Cslib.Communication.Lifting.Lines.Split
