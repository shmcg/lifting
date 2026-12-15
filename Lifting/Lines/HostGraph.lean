/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.HostDefs
public import Lifting.Lines.EOL
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

/-!
# Butterfly host

A route starts at an external address, enters layer zero and overwrites
one bit on each subsequent step. An internal node includes a lane number.
The incoming and outgoing degree bounds are packaged as port injections.
-/
public section

namespace Cslib.Communication.Lifting.Lines.Host

variable {n : ℕ}

abbrev Lane (n : ℕ) := Fin (8 * n + 1)
abbrev Vertex (n : ℕ) := Option (Fin n × Lane n) × Word n
@[expose] def start : Vertex n := (none, zero n)

@[expose] def before : Vertex n → ℕ
  | (none, _) => 0
  | (some (t, _), _) => t.val + 1

@[expose] def after : Vertex n → ℕ
  | (none, _) => n
  | (some (t, _), _) => t.val

@[expose] def arc (u v : Vertex n) : Prop :=
  u = v ∨ before u = after v ∧ ∀ k : Fin n, k.val + 1 ≠ before u → u.2 k = v.2 k

instance decArc (u v : Vertex n) : Decidable (arc u v) := by
  unfold arc
  infer_instance

abbrev Edge (n : ℕ) := { e : Vertex n × Vertex n // arc e.1 e.2 }
@[expose] def src (e : Edge n) : Vertex n := e.val.1
@[expose] def dst (e : Edge n) : Vertex n := e.val.2

theorem ext (e e' : Edge n) (h : src e = src e') (h' : dst e = dst e') : e = e' :=
  Subtype.ext (Prod.ext h h')

theorem card_vertex (n : ℕ) :
    Fintype.card (Vertex n) = (n * (8*n+1) + 1) * 2^n := by
  simp [Vertex, Lane, Word]

private def lane : Vertex n → Lane n
  | (none, _) => 0
  | (some (_, c), _) => c

private def bit (t : ℕ) (v : Vertex n) : Bool :=
  decide (∃ k : Fin n, k.val + 1 = t ∧ v.2 k = true)

private theorem bit_eq (t : ℕ) (v : Vertex n) (k : Fin n) (h : k.val + 1 = t) :
    bit t v = v.2 k := by
  apply Bool.eq_iff_iff.mpr
  rw [bit, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, hl'⟩
    exact (show l = k by omega) ▸ hl'
  · exact fun hk => ⟨k, h, hk⟩

private noncomputable def encode (n : ℕ) :
    Option (Bool × Lane n) ≃ Fin (2 * (8 * n + 1) + 1) :=
  Fintype.equivFinOfCardEq (by simp [Lane])

open scoped Classical

noncomputable def outPort (e : Edge n) : Fin (2 * (8 * n + 1) + 1) :=
  encode n (if src e = dst e then none else
    some (bit (before (src e)) (dst e), lane (dst e)))

noncomputable def inPort (e : Edge n) : Fin (2 * (8 * n + 1) + 1) :=
  encode n (if src e = dst e then none else
    some (bit (after (dst e)) (src e), lane (src e)))

private theorem endpoint (v w : Vertex n)
    (h : before v = before w ∨ after v = after w)
    (hl : lane v = lane w) (ha : v.2 = w.2) : v = w := by
  rcases v with ⟨_ | ⟨i, a⟩, v⟩ <;> rcases w with ⟨_ | ⟨j, b⟩, w⟩ <;>
    simp only [before, after, lane] at h hl ha <;> subst w
  · rfl
  · omega
  · omega
  · obtain rfl : i = j := by omega
    rw [hl]

theorem outPort_inj (e e' : Edge n) (h : src e = src e') (h' : outPort e = outPort e') :
    e = e' := by
  have h₁ : arc (src e) (dst e) := e.property
  have h₂ : arc (src e') (dst e') := e'.property
  rw [outPort, outPort, EmbeddingLike.apply_eq_iff_eq] at h'
  apply ext _ _ h
  split at h' <;> split at h'
  · grind
  · contradiction
  · contradiction
  next a b =>
    obtain ⟨ht, hw⟩ := h₁.resolve_left a
    obtain ⟨ht', hw'⟩ := h₂.resolve_left b
    obtain ⟨hb, hl⟩ := Prod.mk.inj (Option.some.inj h')
    apply endpoint _ _ (.inr (ht.symm.trans ((congrArg before h).trans ht'))) hl
    funext k
    by_cases hk : k.val + 1 = before (src e)
    · rwa [bit_eq _ _ k hk, bit_eq _ _ k (hk.trans (congrArg before h))] at hb
    rw [← hw k hk, h, hw' k (by rwa [← h])]

theorem inPort_inj (e e' : Edge n) (h : dst e = dst e') (h' : inPort e = inPort e') :
    e = e' := by
  have h₁ : arc (src e) (dst e) := e.property
  have h₂ : arc (src e') (dst e') := e'.property
  rw [inPort, inPort, EmbeddingLike.apply_eq_iff_eq] at h'
  apply ext _ _ _ h
  split at h' <;> split at h'
  · grind
  · contradiction
  · contradiction
  next a b =>
    obtain ⟨ht, hw⟩ := h₁.resolve_left a
    obtain ⟨ht', hw'⟩ := h₂.resolve_left b
    obtain ⟨hb, hl⟩ := Prod.mk.inj (Option.some.inj h')
    apply endpoint _ _ (.inl (ht.trans ((congrArg after h).trans ht'.symm))) hl
    funext k
    by_cases hk : k.val + 1 = after (dst e)
    · rwa [bit_eq _ _ k hk, bit_eq _ _ k (hk.trans (congrArg after h))] at hb
    rw [hw k (by rwa [ht]), hw' k (by rwa [ht', ← h]), h]

end Cslib.Communication.Lifting.Lines.Host
