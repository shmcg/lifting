import PCProof.LocalPivot
import PCProof.BoxCount

/-! Simultaneous algebraic simulation. We enumerate all ordered pairs of children,
including repeated pairs. A row can use the pair of available children, repeating
a single one if needed. All masks work for a common surviving row. -/

namespace PCL
namespace Assembly
open Finset
open scoped Classical
noncomputable section
variable {I Z K : Type} [Fintype I] [DecidableEq I] [Field K] {k r D s : ℕ}

abbrev Boxes (I : Type) [Fintype I] [DecidableEq I] (k r : ℕ) := Box (I × Fin k) r

def val (C : Boxes I k r) (a : I × Fin k) : Bool :=
  if h : a ∈ C.1.val then C.2 ⟨a,h⟩ else false
abbrev Points (C : Boxes I k r) := Rep C.1.val (val C)
def fits (C : Boxes I k r) (B : Set (I × Fin k → Bool)) : Prop :=
  ∀ u : Points C, u.val ∈ B

def Narrow (r : ℕ) (B : Set (I × Fin k → Bool)) : Prop :=
  ∀ z ∈ B, ∃ S : Finset (I × Fin k), S.card ≤ r ∧
      ∀ w : I × Fin k → Bool, (∀ i ∈ S, w i = z i) → w ∈ B

lemma chooseBox {B : Set (I × Fin k → Bool)} (h : Narrow r B)
    {z : I × Fin k → Bool} (hz : z ∈ B) :
    ∃ C : Boxes I k r, fits C B ∧ ∀ a ∈ C.1.val, z a = val C a := by
  obtain ⟨S,hS,hs⟩ := h z hz
  let C : Boxes I k r := ⟨⟨S,hS⟩, fun a => z a.val⟩
  have hv : ∀ a ∈ C.1.val, z a = val C a := by
    intro a ha
    rw [val, dif_pos ha]
  exact ⟨C, fun u => hs _ (fun a ha => (u.property a ha).trans (hv a ha).symm), hv⟩

def derives (K : Type) [Field K] (R : (I → Bool) → Z → Prop) (D : ℕ)
    (x : I → Fin k) (C : Boxes I k r) : Prop :=
  PC K R D (pins C.1.val x) (fun i => val C (i, x i))

lemma pinSize (x : I → Fin k) (C : Boxes I k r) :
    (pins C.1.val x).card ≤ r := by
  apply le_trans _ C.1.property
  apply Finset.card_le_card_of_injOn (fun i => (i,x i))
  · exact fun _ hi => (Finset.mem_filter.mp hi).2
  · intro a _ b _ e
    exact congrArg Prod.fst e

lemma derives_sink {R : (I → Bool) → Z → Prop} {B : Set (I × Fin k → Bool)}
    (hr : r ≤ D) (x : I → Fin k) (C : Boxes I k r) (hc : fits C B)
    (a : Z) (h : ∀ u ∈ B, R (fun i => u (i, x i)) a) : derives K R D x C := by
  apply PC.start ((pinSize x C).trans hr)
  refine ⟨a, ?_⟩
  intro z hz
  let u := fun p : I × Fin k => if x p.1 = p.2 then z p.1 else val C p
  have he : ∀ p ∈ C.1.val, u p = val C p := by
    rintro ⟨i,j⟩ hp
    by_cases heq : x i = j
    · subst j
      simpa [u] using hz i (mem_filter.mpr ⟨mem_univ _,hp⟩)
    · simp [u, heq]
  have hu : u ∈ B := hc ⟨u,he⟩
  simpa [u] using h u hu

abbrev Parts (r : ℕ) (B : Bool → Set (I × Fin k → Bool)) :=
  {j : Bool × Boxes I k r // fits j.2 (B j.1)}

def loss (k r D n M : ℕ) : ℕ := 2 * M * 2^n * k^(n-D) * 2^n * k^r
def reject (K : Type) [Field K] (R : (I → Bool) → Z → Prop) (D : ℕ)
    (C : Boxes I k r) (B : Bool → Set (I × Fin k → Bool)) : Set (I → Fin k) :=
  {x | (∀ u : Points C, ∃ t, u.val ∈ B t) ∧
       (∀ t (A : Boxes I k r), fits A (B t) → derives K R D x A) ∧
       ¬ derives K R D x C}

lemma reject_bound (K : Type) [Field K] (R : (I → Bool) → Z → Prop)
    (hk : 0 < k) (hr : r ≤ D)
    (C : Boxes I k r) (B : Bool → Set (I × Fin k → Bool)) (hB : ∀ t, Narrow r (B t)) :
    (reject K R D C B).ncard ≤ loss k r D (Fintype.card I) (Fintype.card (Boxes I k r)) := by
  by_cases hc : ∀ u : Points C, ∃ t, u.val ∈ B t
  case neg =>
    have he : reject K R D C B = ∅ := Set.eq_empty_of_forall_notMem fun _ hx => hc hx.1
    simp [he]
  have hsel : ∀ u : Points C, ∃ j : Parts r B,
      ∀ a ∈ j.val.2.1.val, u.val a = val j.val.2 a := by
    intro u
    obtain ⟨t, ht⟩ := hc u
    obtain ⟨A,hA,ha⟩ := chooseBox (hB t) ht
    exact ⟨⟨(t,A),hA⟩,ha⟩
  let f := fun u => (hsel u).choose
  let H := fun (j : Parts r B) (u : Points C) => if f u = j then (1:K) else 0
  have sub : reject K R D C B ⊆ {x | ¬ Works C.1.val (val C) H D x} := by
    rintro x ⟨_, known, no⟩ ⟨b, kill, high⟩
    apply no
    refine local_step (fun u : Points C => fun i => u.val (i,x i)) H b
      (pins C.1.val x) (fun i => val C (i,x i))
      (fun j => pins j.val.2.1.val x) (fun j i => val j.val.2 (i,x i))
      ?_ ?_ ?_ kill high ((pinSize x C).trans hr) ?_
    · exact fun u i hi => u.property _ (mem_filter.mp hi).2
    · intro u
      rw [Fintype.sum_eq_single (f u)]
      · simp [H]
      intro j hj
      exact if_neg (Ne.symm hj)
    · intro j u hj i hi
      have hj' : f u = j := by
        by_contra hh
        exact hj (if_neg hh)
      subst j
      exact (hsel u).choose_spec _ (mem_filter.mp hi).2
    · exact fun j => known _ _ j.property
  refine (Set.ncard_le_ncard sub).trans ((pivot_bound C.1.val (val C) H D hk).trans ?_)
  have hj : Fintype.card (Parts r B) ≤ 2 * Fintype.card (Boxes I k r) := by
    simpa only [Fintype.card_prod, Fintype.card_bool] using
       (Fintype.card_subtype_le (fun j : Bool × Boxes I k r => fits j.2 (B j.1)))
  unfold loss
  gcongr
  · exact hk
  · exact C.1.property


lemma avoid {X A : Type} [Fintype X] [Fintype A] {L : ℕ} (E : A → Set X)
    (h : ∀ i, (E i).ncard ≤ L) (hlt : Fintype.card A * L < Fintype.card X) :
    ∃ x, ∀ i, x ∉ E i := by
  let U := fun i => (E i).toFinset
  have bound : (univ.biUnion U).card < (univ : Finset X).card := by
    apply lt_of_le_of_lt card_biUnion_le
    have hL : ∀ i ∈ (univ : Finset A), (U i).card ≤ L := by
      intro i _
      exact (Set.ncard_eq_toFinset_card' (E i)) ▸ h i
    apply lt_of_le_of_lt (sum_le_card_nsmul univ _ L hL)
    simpa using hlt
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card bound
  exact ⟨x, fun i hi => hx (mem_biUnion.mpr ⟨i,mem_univ _, Set.mem_toFinset.mpr hi⟩)⟩

theorem assemble (K : Type) [Field K] {R : (I → Bool) → Z → Prop}
    (A : RectDAG (I → Fin k) (I × Fin k → Bool) Z (fun x u => R (fun i => u (i,x i))) s)
    (hk : 0 < k) (hr : r ≤ D) (hw : ∀ v, Narrow r (A.B v))
    (budget : s*s*Fintype.card (Boxes I k r) *
      loss k r D (Fintype.card I) (Fintype.card (Boxes I k r)) < k^Fintype.card I) :
    Refutes K R D := by
  let idx := (Bool → Fin s) × Boxes I k r
  let E : idx → Set (I → Fin k) := fun p => reject K R D p.2 (fun t => A.B (p.1 t))
  obtain ⟨x, hx⟩ := avoid E (fun p => reject_bound K R hk hr p.2
    (fun t => A.B (p.1 t)) (fun t => hw _)) (by
      simpa [idx, Fintype.card_prod, Fintype.card_fun, pow_two] using budget)
  have ok : ∀ v, x ∈ A.A v → ∀ C : Boxes I k r, fits C (A.B v) → derives K R D x C := by
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro hxv C hC
      rcases A.step v with ⟨a,ha⟩ | ⟨u,w,hu,hw',step⟩
      · exact derives_sink hr x C hC a (ha x hxv)
      have go : ∀ f : Bool → Fin s, (∀ i, f i < v ∧ x ∈ A.A (f i)) →
          (∀ y : Points C, ∃ i, y.val ∈ A.B (f i)) → derives K R D x C := by
        intro f hf cover
        by_contra no
        exact hx (f,C) ⟨cover, fun i => ih (f i) (hf i).1 (hf i).2, no⟩
      have H := fun y : Points C => step x hxv y.val (hC y)
      by_cases xu : x ∈ A.A u
      · by_cases xw : x ∈ A.A w
        · apply go (fun t => if t then u else w)
          · intro i; cases i
            · exact ⟨hw',xw⟩
            · exact ⟨hu,xu⟩
          · intro y
            rcases H y with h | h
            · exact ⟨true,h.2⟩
            · exact ⟨false,h.2⟩
        · exact go (fun _ => u) (fun _ => ⟨hu,xu⟩)
            (fun y => ⟨true, ((H y).resolve_right (fun h => xw h.1)).2⟩)
      · have h := fun y => (H y).resolve_left (fun h => xu h.1)
        let y₀ : Points C := ⟨val C, fun _ _ => rfl⟩
        exact go (fun _ => w) (fun _ => ⟨hw',(h y₀).1⟩) (fun y => ⟨true,(h y).2⟩)
  let C : Boxes I k r := ⟨⟨∅, by simp⟩, fun _ => false⟩
  have h := ok A.root (by rw [A.rootA]; trivial) C (by rw [A.rootB]; intro; trivial)
  simpa [derives, pins, val, C, Refutes] using h

end
end Assembly
end PCL
