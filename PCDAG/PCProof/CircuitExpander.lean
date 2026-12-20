import PCProof.TseitinSigns
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded incidence system by a counting argument

Take 18 arbitrary destinations per vertex. A union bound gives a table
hitting every pair of sets of relative sizes at least 1/3 and 1/4.
Delete arcs to targets with excessive indegree, as well as self loops.
Keep their variable indices unused. The remaining graph has bounded
degree and no balanced cut of size at most 1/24 of the vertex count.
-/

namespace PCL.Expander
open Finset

abbrev Arc (V : Type) := Fin 18 × V

variable {V : Type} [DecidableEq V] [Fintype V] {a : ℕ}

def avoids (a : ℕ) (p : Finset V × Finset V) : Finset (Arc V → V) :=
  if p.1.card = 8*a ∧ p.2.card = 6*a then
    Fintype.piFinset fun e : Arc V => if e.2 ∈ p.1 then p.2ᶜ else univ
  else ∅

lemma avoid_count (hv : Fintype.card V = 24*a) (p : Finset V × Finset V) :
    (avoids a p).card ≤ ((18*a)^(8*a) * (24*a)^(16*a))^18 := by
  unfold avoids
  split
  · rename_i h
    rw [Fintype.card_piFinset, Fintype.prod_prod_type]
    have he : ∀ v : V, (if v ∈ p.1 then p.2ᶜ else (univ : Finset V)).card =
        if v ∈ p.1 then 18*a else 24*a := by
      intro v
      split
      · rw [card_compl,hv,h.2]
        omega
      · rw [card_univ,hv]
    simp only [he, prod_const, card_univ, Fintype.card_fin]
    rw [Finset.prod_ite]
    have hfilter : (univ.filter fun v : V => v ∉ p.1) = p.1ᶜ := by
      ext
      simp
    have hcomp : Fintype.card V - (8*a) = 16*a := by omega
    simp [filter_mem_eq_inter,hfilter,card_compl,h.1,hcomp]
  · simp

lemma count_lt (ha : 0 < a) :
    (2^(24*a) * 2^(24*a)) * ((18*a)^(8*a) * (24*a)^(16*a))^18 <
      (24*a)^(18*(24*a)) := by
  have h0 : 4^3 * (18*a)^18 < (24*a)^18 := by
    rw [mul_pow, ← mul_assoc, mul_pow]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have h := Nat.pow_lt_pow_left h0 (show 8*a ≠ 0 by omega)
  have h' := Nat.mul_lt_mul_of_pos_right h
      (show 0 < ((24*a)^(16*a))^18 by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add] at h'
  rw [← mul_pow, mul_pow _ _ 18, ← pow_mul, ← pow_mul, ← mul_assoc]
  rw [show 2*2 = (4:ℕ) by decide, show 24*a = 3*(8*a) by omega, show 8*a*18 = 18*(8*a) by omega, show 18*(3*(8*a)) = 18*(8*a)+16*a*18 by omega]
  rw [show 24*a = 3*(8*a) by omega] at h'
  exact h'

/-- Every sufficiently large ordered pair of sets is hit by an arc. -/
theorem hits (hv : Fintype.card V = 24*a) (ha : 0 < a) :
    ∃ f : Arc V → V, ∀ S T : Finset V, 8*a ≤ S.card → 6*a ≤ T.card →
      ∃ e : Arc V, e.2 ∈ S ∧ f e ∈ T := by
  let B := (univ : Finset (Finset V × Finset V)).biUnion (avoids a)
  have hcard : B.card < (univ : Finset (Arc V → V)).card := by
    calc
      B.card ≤ ∑ p : Finset V × Finset V, (avoids a p).card := card_biUnion_le
      _ ≤ ∑ _p : Finset V × Finset V, ((18*a)^(8*a) * (24*a)^(16*a))^18 :=
        sum_le_sum (fun p _ => avoid_count hv p)
      _ < _ := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_finset, hv,
          Fintype.card_fun, Arc, Fintype.card_fin, smul_eq_mul]
        exact count_lt ha
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨f, ?_⟩
  intro S T hS hT
  obtain ⟨s,hs,hs'⟩ := exists_subset_card_eq hS
  obtain ⟨t,ht,ht'⟩ := exists_subset_card_eq hT
  by_contra hbad
  apply hf
  refine mem_biUnion.mpr ⟨(s,t), mem_univ _, ?_⟩
  unfold avoids
  rw [if_pos (show s.card = 8*a ∧ t.card = 6*a from ⟨hs',ht'⟩)]
  apply Fintype.mem_piFinset.mpr
  intro e
  change f e ∈ if e.2 ∈ s then tᶜ else univ
  split
  · rename_i h
    exact mem_compl.mpr (fun hm => hbad ⟨e,hs h,ht hm⟩)
  · exact mem_univ _
def incoming (f : Arc V → V) (v : V) : Finset (Arc V) :=
  univ.filter fun e => f e = v

def heavy (f : Arc V → V) : Finset V :=
  univ.filter fun v => 432 < (incoming f v).card

lemma heavy_small (hv : Fintype.card V = 24*a) (f : Arc V → V) :
    (heavy f).card ≤ a := by
  have hsum : ∑ v, (incoming f v).card = 432*a := by
    have h : Set.MapsTo f ↑(univ : Finset (Arc V)) ↑(univ : Finset V) :=
      fun _ _ => mem_univ _
    unfold incoming
    rw [← card_eq_sum_card_fiberwise h, card_univ, Fintype.card_prod, Fintype.card_fin, hv]
    omega
  have hb : (heavy f).card * 432 ≤ 432*a := by
    calc
      _ = ∑ _v ∈ heavy f, 432 := by simp
      _ ≤ ∑ v ∈ heavy f, (incoming f v).card := by
        exact sum_le_sum fun v h => ((mem_filter.mp h).2).le
      _ ≤ ∑ v, (incoming f v).card := by
        exact sum_le_sum_of_subset (subset_univ _)
      _ = _ := hsum
  omega

/-- Dead arc slots are retained as unused variables. -/
def active (f : Arc V → V) (e : Arc V) : Prop :=
  f e ∉ heavy f ∧ e.2 ≠ f e

instance (f : Arc V → V) (e : Arc V) : Decidable (active f e) := by
  unfold active
  infer_instance

def star (f : Arc V → V) (v : V) : Finset (Arc V) :=
  univ.filter fun e => active f e ∧ (e.2 = v ∨ f e = v)

lemma mem_star (f : Arc V → V) (v : V) (e : Arc V) :
    e ∈ star f v ↔ active f e ∧ (e.2 = v ∨ f e = v) := by
  simp only [star,mem_filter,mem_univ,true_and]

lemma bounded (f : Arc V → V) (v : V) : (star f v).card ≤ 450 := by
  let out : Finset (Arc V) := univ ×ˢ ({v} : Finset V)
  let inn : Finset (Arc V) := if v ∈ heavy f then ∅ else incoming f v
  have hout : out.card = 18 := by simp [out]
  have hinn : inn.card ≤ 432 := by
    unfold inn
    split
    · simp
    · rename_i h
      by_contra! h'
      exact h (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have sub : star f v ⊆ out ∪ inn := by
    intro e he
    obtain ⟨ha,h|h⟩ := (mem_star f v e).mp he
    · exact mem_union_left _ (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr h⟩)
    · apply mem_union_right
      have h' : v ∉ heavy f := h ▸ ha.1
      rw [show inn = incoming f v by exact if_neg h']
      exact mem_filter.mpr ⟨mem_univ _,h⟩
  have hle := (card_le_card sub).trans (card_union_le _ _)
  omega

lemma incidence (f : Arc V → V) (e : Arc V) :
    (∑ v, if e ∈ star f v then (1 : ZMod 2) else 0) = 0 := by
  by_cases ha : active f e
  · have hsplit : ∀ v, (if e ∈ star f v then (1 : ZMod 2) else 0) =
        (if e.2 = v then 1 else 0) + (if f e = v then 1 else 0) := by
      intro v
      by_cases he : e.2 = v
      · subst v
        simp [mem_star,ha,Ne.symm ha.2]
      · simp [mem_star,ha,he]
    simp only [hsplit, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    decide
  · simp [mem_star,ha]

lemma crossing (f : Arc V → V) (S : Finset V) (e : Arc V)
    (ha : active f e) (hs : e.2 ∈ S) (ht : f e ∉ S) :
    e ∈ cut (star f) S := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [sum_eq_single_of_mem e.2 hs]
  · simp [mem_star,ha]
  intro v hv hne
  have hne' : f e ≠ v := fun h => ht (h.symm ▸ hv)
  simp [mem_star,hne',Ne.symm hne]

/-- Every balanced shore has more than a crossing edges. -/
lemma gap (hv : Fintype.card V = 24*a) (f : Arc V → V)
    (hhit : ∀ S T : Finset V, 8*a ≤ S.card → 6*a ≤ T.card →
      ∃ e : Arc V, e.2 ∈ S ∧ f e ∈ T) :
    ShoreGap (star f) a := by
  intro S hsmall hcut
  by_contra! hbig
  let T := (S ∪ (heavy f ∪ (cut (star f) S).image f))ᶜ
  have hT : 6*a ≤ T.card := by
    unfold T
    rw [card_compl]
    have hsize := card_union_le S (heavy f ∪ (cut (star f) S).image f)
    have hsize' := card_union_le (heavy f) ((cut (star f) S).image f)
    have hi : ((cut (star f) S).image f).card ≤ a := card_image_le.trans hcut
    have hw := heavy_small hv f
    omega
  obtain ⟨e,hs,ht⟩ := hhit S T (by omega) hT
  simp only [T,mem_compl,mem_union,not_or] at ht
  have ha : active f e := ⟨ht.2.1,fun h => ht.1 (h ▸ hs)⟩
  exact ht.2.2 (mem_image_of_mem f (crossing f S e ha hs ht.1))

/-- A bounded incidence matrix with 24a vertices, 432a variable slots and
closure of small shores up to width a. -/
theorem exists_star (a : ℕ) (ha : 0 < a) :
    ∃ A : Fin (24*a) → Finset (Arc (Fin (24*a))),
      (∀ i, (∑ v, if i ∈ A v then (1 : ZMod 2) else 0) = 0) ∧
      (∀ v, (A v).card ≤ 450) ∧ ShoreGap A a := by
  obtain ⟨f,hf⟩ := hits (Fintype.card_fin (24*a)) ha
  exact ⟨star f,incidence f,bounded f,gap (Fintype.card_fin _) f hf⟩

end PCL.Expander
