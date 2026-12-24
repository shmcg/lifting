module

public import Lifting.Collision.Rect
public import Lifting.Collision.Word
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-! # Bounded messages recording Alice's shares of named words -/

@[expose] public section

namespace Collision
open Finset
open scoped Classical
noncomputable section

abbrev Share (ℓ : ℕ) := Fin ℓ → Symbol
abbrev Record (n ℓ r : ℕ) := Fin r → Option (Fin n × Share ℓ)

variable {n ℓ r s k : ℕ}

theorem word_size (hn : n = k * 2^ℓ + 1) (hl : 0 < ℓ) :
    n ≤ 2^((k+18)*ℓ) ∧ Fintype.card (Record n ℓ r) ≤ 2^(((k+18)*ℓ)*r) := by
  have hn' : n ≤ 2^(k+ℓ) := by
    rw [hn, pow_add]
    have h : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h' : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    nlinarith
  have hw : k+ℓ+15*ℓ+1 ≤ (k+18)*ℓ := by nlinarith
  refine ⟨hn'.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  have hc : Fintype.card (Share ℓ) = 2^(15*ℓ) := by
    simp only [Share, Symbol, Cslib.BitString, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_prod, Fintype.card_bool, pow_mul]
    norm_num
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, hc, pow_mul 2 ((k+18)*ℓ) r]
  apply Nat.pow_le_pow_left
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) hw)
  rw [pow_succ, pow_add]
  have h : 1 ≤ (2:ℕ)^(k+ℓ) * 2^(15*ℓ) := by exact Nat.mul_pos (by positivity) (by positivity)
  have := Nat.mul_le_mul_right (2^(15*ℓ)) hn'
  omega

def stores (d : Record n ℓ r) (i : Fin n) (u : Share ℓ) : Prop :=
  ∃ j, d j = some (i,u)

theorem encode (x : Raw n ℓ) (S : Finset (Fin n)) (h : S.card ≤ r) :
    ∃ d : Record n ℓ r, ∀ i u, stores d i u ↔ i ∈ S ∧ u = x i := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin r) by simpa using h)
  let v (j : S) := some (j.val, x j)
  refine ⟨Function.extend e v (fun _ => none), ?_⟩
  intro i u
  constructor
  · rintro ⟨j,hj⟩
    by_cases H : ∃ a, e a = j
    · obtain ⟨a, rfl⟩ := H
      rw [e.injective.extend_apply] at hj
      simp only [v, Option.some.injEq, Prod.mk.injEq] at hj
      rcases hj with ⟨rfl,rfl⟩
      exact ⟨a.property,rfl⟩
    · rw [Function.extend_apply' _ _ _ H] at hj
      contradiction
  · rintro ⟨hi,rfl⟩
    exact ⟨e ⟨i,hi⟩, e.injective.extend_apply _ _ _⟩

def evalWord (u v : Share ℓ) : Fin ℓ → Bool :=
  fun j => Cslib.Communication.Conical.maskedIP (u j) (v j)

def distinct (g : Record n ℓ r) (d : Record n ℓ s) (y : Raw n ℓ) : Prop :=
  ∀ i j u v, (stores g i u ∨ stores d i u) → (stores g j v ∨ stores d j v) →
      evalWord u (y i) = evalWord v (y j) → i = j

theorem distinct_iff {g : Record n ℓ r} {d : Record n ℓ s} {x y : Raw n ℓ}
    {G J : Finset (Fin n)}
    (hg : ∀ i u, stores g i u ↔ i ∈ G ∧ u = x i)
    (hd : ∀ i u, stores d i u ↔ i ∈ J ∧ u = x i) :
    distinct g d y ↔ Set.InjOn (z x y) ↑(G ∪ J) := by
  constructor
  · intro h i hi j hj he
    apply h i j (x i) (x j) _ _ he
    · simpa [hg,hd] using hi
    · simpa [hg,hd] using hj
  · intro h i j u v hi hj he
    simp only [hg, hd, ← or_and_right] at hi hj
    rcases hi with ⟨hi,rfl⟩
    rcases hj with ⟨hj,rfl⟩
    exact h (mem_union.mpr hi) (mem_union.mpr hj) he

def truthful (x : Raw n ℓ) (g : Record n ℓ r) : Prop :=
  ∀ i u, stores g i u → u = x i

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- Bob can name a pair colliding on all rows consistent with these records. -/
theorem decode {g : Record n ℓ r} {d : Record n ℓ s} {y : Raw n ℓ}
    (hf : ¬ distinct g d y) :
    ∃ p : Pair n, ∀ x : Raw n ℓ, truthful x g → truthful x d →
       z x y p.val.1 = z x y p.val.2 := by
  unfold distinct at hf
  push Not at hf
  obtain ⟨i,j,u,v,hi,hj,he,hne⟩ := hf
  refine ⟨⟨(i,j),hne⟩, ?_⟩
  intro x hg hd
  have hu : u = x i := hi.elim (hg i u) (hd i u)
  have hv : v = x j := hj.elim (hg j v) (hd j v)
  rw [hu,hv] at he
  exact he

end
end Collision
