import PCProof.TseitinSigns
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded incidence system by a counting argument

Take 1024 arbitrary destinations per vertex. A union bound gives a table
hitting every pair of sets of relative size at least 1/24.
Delete arcs to targets with excessive indegree, as well as self loops.
Keep their variable indices unused. The remaining graph has bounded
degree and no balanced cut of size at most 1/48 of the vertex count.
-/

namespace PCL.UniformBase
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
open Finset

abbrev Arc (V : Type) := Fin 1024 × V

variable {V : Type} [DecidableEq V] [Fintype V] {a : ℕ}

def avoids (a : ℕ) (p : Finset V × Finset V) : Finset (Arc V → V) :=
  if p.1.card = 2*a ∧ p.2.card = 2*a then
    Fintype.piFinset fun e : Arc V => if e.2 ∈ p.1 then p.2ᶜ else univ
  else ∅

lemma avoid_count (hv : Fintype.card V = 48*a) (p : Finset V × Finset V) :
    (avoids a p).card ≤ ((46*a)^(2*a) * (48*a)^(46*a))^1024 := by
  unfold avoids
  split
  · rename_i h
    rw [Fintype.card_piFinset, Fintype.prod_prod_type]
    have he : ∀ v : V, (if v ∈ p.1 then p.2ᶜ else (univ : Finset V)).card =
        if v ∈ p.1 then 46*a else 48*a := by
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
    have hcomp : Fintype.card V - (2*a) = 46*a := by omega
    simp [filter_mem_eq_inter,hfilter,card_compl,h.1,hcomp]
  · simp

lemma count_lt (ha : 0 < a) :
    (2^(48*a) * 2^(48*a)) * ((46*a)^(2*a) * (48*a)^(46*a))^1024 <
      (48*a)^(1024*(48*a)) := by
  have h0 : 4^24 * (46*a)^1024 < (48*a)^1024 := by
    rw [mul_pow, ← mul_assoc, mul_pow]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    have h : 4^3 * (46:ℕ)^128 < 48^128 := by decide
    have hh := Nat.pow_lt_pow_left h (show (8:ℕ) ≠ 0 by decide)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hh
    exact hh
  have h := Nat.pow_lt_pow_left h0 (show 2*a ≠ 0 by omega)
  have h' := Nat.mul_lt_mul_of_pos_right h
      (show 0 < ((48*a)^(46*a))^1024 by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add] at h'
  rw [← mul_pow, mul_pow _ _ 1024, ← pow_mul, ← pow_mul, ← mul_assoc]
  rw [show 2*2 = (4:ℕ) by decide, show 48*a = 24*(2*a) by omega, show 2*a*1024 = 1024*(2*a) by omega, show 1024*(24*(2*a)) = 1024*(2*a)+46*a*1024 by omega]
  rw [show 48*a = 24*(2*a) by omega] at h'
  exact h'

/-- Every sufficiently large ordered pair of sets is hit by an arc. -/
theorem hits (hv : Fintype.card V = 48*a) (ha : 0 < a) :
    ∃ f : Arc V → V, ∀ S T : Finset V, 2*a ≤ S.card → 2*a ≤ T.card →
      ∃ e : Arc V, e.2 ∈ S ∧ f e ∈ T := by
  let B := (univ : Finset (Finset V × Finset V)).biUnion (avoids a)
  have hcard : B.card < (univ : Finset (Arc V → V)).card := by
    calc
      B.card ≤ ∑ p : Finset V × Finset V, (avoids a p).card := card_biUnion_le
      _ ≤ ∑ _p : Finset V × Finset V, ((46*a)^(2*a) * (48*a)^(46*a))^1024 :=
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
  rw [if_pos (show s.card = 2*a ∧ t.card = 2*a from ⟨hs',ht'⟩)]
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
  univ.filter fun v => 49152 < (incoming f v).card

lemma heavy_small (hv : Fintype.card V = 48*a) (f : Arc V → V) :
    (heavy f).card ≤ a := by
  have hsum : ∑ v, (incoming f v).card = 49152*a := by
    have h : Set.MapsTo f ↑(univ : Finset (Arc V)) ↑(univ : Finset V) :=
      fun _ _ => mem_univ _
    unfold incoming
    rw [← card_eq_sum_card_fiberwise h, card_univ, Fintype.card_prod, Fintype.card_fin, hv]
    omega
  have hb : (heavy f).card * 49152 ≤ 49152*a := by
    calc
      _ = ∑ _v ∈ heavy f, 49152 := by simp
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

lemma bounded (f : Arc V → V) (v : V) : (star f v).card ≤ 50176 := by
  let out : Finset (Arc V) := univ ×ˢ ({v} : Finset V)
  let inn : Finset (Arc V) := if v ∈ heavy f then ∅ else incoming f v
  have hout : out.card = 1024 := by simp [out]
  have hinn : inn.card ≤ 49152 := by
    unfold inn
    split
    · simp
    · rename_i h
      by_contra! h'
      exact h (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have sub : star f v ⊆ out ∪ inn := by
    intro e he
    have ha := ((mem_star f v e).mp he).1
    refine (Finset.mem_union (s := out) (t := inn) (a := e)).mpr ?_
    apply Or.elim ((mem_star f v e).mp he).2
    · intro h
      exact Or.inl (mem_product.mpr ⟨mem_univ _,mem_singleton.mpr h⟩)
    · intro h
      apply Or.inr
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
lemma gap (hv : Fintype.card V = 48*a) (f : Arc V → V)
    (hhit : ∀ S T : Finset V, 2*a ≤ S.card → 2*a ≤ T.card →
      ∃ e : Arc V, e.2 ∈ S ∧ f e ∈ T) :
    ∀ S : Finset V, 4*a ≤ S.card → S.card ≤ 44*a → a < (cut (star f) S).card := by
  intro S hbig hsmall
  by_contra! hcut
  let T := (S ∪ (heavy f ∪ (cut (star f) S).image f))ᶜ
  have hT : 2*a ≤ T.card := by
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

/-- A bounded incidence matrix with 48a vertices, 49152a variable slots and
a cut lower bound away from the extremal sizes. -/
theorem exists_star (a : ℕ) (ha : 0 < a) :
    ∃ A : Fin (48*a) → Finset (Arc (Fin (48*a))),
      (∀ i, (∑ v, if i ∈ A v then (1 : ZMod 2) else 0) = 0) ∧
      (∀ v, (A v).card ≤ 50176) ∧
      ∀ S : Finset (Fin (48*a)), 4*a ≤ S.card → S.card ≤ 44*a → a < (cut A S).card := by
  obtain ⟨f,hf⟩ := hits (Fintype.card_fin (48*a)) ha
  exact ⟨star f,incidence f,bounded f,gap (Fintype.card_fin _) f hf⟩

end PCL.UniformBase
