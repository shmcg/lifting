import PCProof.Circuit
import Mathlib.Data.Nat.Pairing

/-!
# A single monotone function accepting the incidence data as input

The graph data and charges use two bits per Boolean parameter.
With both encodings enabled on any pair the function accepts. Otherwise the
only possible accepting input has exactly one bit enabled on each pair.
It specifies a unique instance, whose local tables are indexed by sorted
incident edges. The remaining test is membership in a binary linear span.
-/

namespace PCL.Uniform

open Finset

variable {V I W E Q : Type} {d : ℕ} [DecidableEq I] [DecidableEq E] [DecidableEq Q]

abbrev Port (V I W Q : Type) (d : ℕ) :=
  ((V × I) ⊕ W) × Bool ⊕ W × (Fin d → Q)

theorem length_eq (V I W Q : Type) [Fintype V] [Fintype I] [Fintype W] [Fintype Q]
    (d : ℕ) :
    Fintype.card (Port V I W Q d) =
      (Fintype.card V * Fintype.card I + Fintype.card W) * 2 +
        Fintype.card W * Fintype.card Q ^ d := by
  simp [Port]

/-- Concrete edge numbering for two directions and finite integer labels. -/
def edgeOrder {n b : ℕ} : (Bool × Fin n × Fin b × Fin n) ↪ ℕ where
  toFun x := Nat.pair (if x.1 then 1 else 0)
    (Nat.pair x.2.1.val (Nat.pair x.2.2.1.val x.2.2.2.val))
  inj' := by
    rintro ⟨a,i,j,k⟩ ⟨c,p,q,r⟩ h
    cases a <;> cases c <;> simp [Fin.val_inj] at h ⊢ <;> exact h

def rails (A : V → Finset I) (c : W → ZMod 2) : ((V × I) ⊕ W) → Bool
  | .inl (v,i) => decide (i ∈ A v)
  | .inr w => decide (c w = 1)

lemma rails_inj (A B : V → Finset I) (c e : W → ZMod 2)
    (h : rails A c = rails B e) : A = B ∧ c = e := by
  constructor
  · funext v
    ext i
    simpa [rails] using congrFun h (.inl (v,i))
  · funext w
    have h' : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b := by decide
    exact h' _ _ (congrFun h (.inr w))

def before (order : E ↪ ℕ) (S : Finset E) (e : E) :=
  S.filter fun a => order a < order e

omit [DecidableEq E] in
lemma earlier (order : E ↪ ℕ) (S : Finset E) {e f : E}
    (he : e ∈ S) (hlt : order e < order f) :
    (before order S e).card < (before order S f).card := by
  apply Finset.card_lt_card
  refine ⟨?_,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,lt_trans (mem_filter.mp hi).2 hlt⟩
  · intro h
    exact lt_irrefl (order e) (mem_filter.mp (h (mem_filter.mpr ⟨he,hlt⟩))).2

def slot (order : E ↪ ℕ) (S : Finset E) (hs : S.card ≤ d) : ↥S ↪ Fin d where
  toFun i := ⟨(before order S i.val).card, lt_of_lt_of_le (by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro h
    exact lt_irrefl _ (mem_filter.mp (h i.property)).2) hs⟩
  inj' := by
    intro i j h
    have hh : (before order S i.val).card = (before order S j.val).card :=
      congrArg Fin.val h
    apply Subtype.ext
    apply order.injective
    exact le_antisymm
      (le_of_not_gt fun hlt => (earlier order S j.property hlt).ne hh.symm)
      (le_of_not_gt fun hlt => (earlier order S i.property hlt).ne hh)

/-- The d address slots are read in increasing order of edge number. -/
def rowPort (star : W → Finset E) (order : E ↪ ℕ)
    (hd : ∀ w, (star w).card ≤ d) (p : W × (Fin d → Q)) : SpanGame.Port star Q :=
  ⟨p.1, fun i => p.2 (slot order _ (hd p.1) i)⟩

omit [DecidableEq Q] [DecidableEq E] in
lemma rowPort_surjective [Nonempty Q] (star : W → Finset E) (order : E ↪ ℕ)
    (hd : ∀ w, (star w).card ≤ d) :
    Function.Surjective (rowPort (Q := Q) star order hd) := by
  classical
  rintro ⟨w,f⟩
  let b := slot order (star w) (hd w)
  let defaultQ : Fin d → Q := fun _ => Classical.arbitrary Q
  refine ⟨(w,Function.extend b f defaultQ), ?_⟩
  unfold rowPort
  congr 1
  funext i
  exact b.injective.extend_apply f defaultQ i

def data (star : W → Finset E) (order : E ↪ ℕ) (hd : ∀ w, (star w).card ≤ d)
    (z : Port V I W Q d → Prop) (p : SpanGame.Port star Q) : Prop :=
  ∃ t : W × (Fin d → Q), rowPort star order hd t = p ∧ z (.inr t)

def accepts (mk : (V → Finset I) → W → Finset E) (order : E ↪ ℕ)
    (z : Port V I W Q d → Prop) : Prop :=
  (∃ r, z (.inl (r,true)) ∧ z (.inl (r,false))) ∨
  ∃ (A : V → Finset I) (c : W → ZMod 2) (hd : ∀ w, (mk A w).card ≤ d),
    (∀ r, z (.inl (r,rails A c r))) ∧
    SpanGame.accepts (mk A) c (data (mk A) order hd z)

theorem monotone (mk : (V → Finset I) → W → Finset E) (order : E ↪ ℕ) :
    Monotone (accepts (Q := Q) (d := d) mk order) := by
  intro z z' h
  show accepts mk order z → accepts mk order z'
  rintro (⟨r,ha,hb⟩|⟨A,c,hd,hr,hdata⟩)
  · exact Or.inl ⟨r,h _ ha,h _ hb⟩
  · refine Or.inr ⟨A,c,hd,fun r => h _ (hr r), ?_⟩
    refine SpanGame.monotone (mk A) c ?_ hdata
    intro p hp
    obtain ⟨t,ht,hen⟩ := hp
    exact ⟨t,ht,h _ hen⟩

def pack (mk : (V → Finset I) → W → Finset E) (order : E ↪ ℕ)
    (A : V → Finset I) (c : W → ZMod 2) (hd : ∀ w, (mk A w).card ≤ d)
    (f : SpanGame.Port (mk A) Q → Prop) : Port V I W Q d → Prop
  | .inl (r,b) => b = rails A c r
  | .inr t => f (rowPort (mk A) order hd t)

theorem pack_iff [Nonempty Q] (mk : (V → Finset I) → W → Finset E)
    (order : E ↪ ℕ) (A : V → Finset I) (c : W → ZMod 2)
    (hd : ∀ w, (mk A w).card ≤ d) (f : SpanGame.Port (mk A) Q → Prop) :
    accepts mk order (pack mk order A c hd f) ↔ SpanGame.accepts (mk A) c f := by
  have heq : data (mk A) order hd (pack mk order A c hd f) = f := by
    funext p
    apply propext
    constructor
    · rintro ⟨t,rfl,ht⟩
      exact ht
    · intro hp
      obtain ⟨t,ht⟩ := rowPort_surjective (Q := Q) (mk A) order hd p
      exact ⟨t,ht,show f (rowPort (mk A) order hd t) from ht.symm ▸ hp⟩
  constructor
  · rintro (⟨r,ht,hf⟩|⟨B,e,hb,hrails,h⟩)
    · have ht' : true = rails A c r := ht
      have hf' : false = rails A c r := hf
      exact Bool.noConfusion (ht'.trans hf'.symm)
    · have hr : rails B e = rails A c := funext hrails
      obtain ⟨rfl,rfl⟩ := rails_inj B A e c hr
      rw [← heq]
      exact h
  · intro h
    refine Or.inr ⟨A,c,hd,fun _ => rfl,?_⟩
    rw [heq]
    exact h

def padded (mk : (V → Finset I) → W → Finset E) (order : E ↪ ℕ)
    {L : ℕ} (ports : Port V I W Q d ↪ Fin L) (z : Fin L → Prop) : Prop :=
  accepts mk order (fun p => z (ports p))

theorem padded_monotone (mk : (V → Finset I) → W → Finset E) (order : E ↪ ℕ)
    {L : ℕ} (ports : Port V I W Q d ↪ Fin L) :
    Monotone (padded mk order ports) := by
  intro z z' hz
  exact monotone mk order (a := fun p => z (ports p)) (b := fun p => z' (ports p))
    (fun p => hz _)

/-- The two hard inputs agree on all parameter rails, so any separating
input bit must be a local address pattern of the encoded instance. -/
noncomputable def asPaddedDag [Nonempty W] [Nonempty Q] [Fintype W] [Fintype E] [Fintype Q]
    (mk : (V → Finset I) → W → Finset E) (order : E ↪ ℕ)
    (A : V → Finset I) (charge : W → ZMod 2) (hd : ∀ w, (mk A w).card ≤ d)
    (even : ∀ i, (∑ w, if i ∈ mk A w then (1 : ZMod 2) else 0) = 0)
    (odd : ∑ w, charge w = 1)
    {L : ℕ} (ports : Port V I W Q d ↪ Fin L) {s : ℕ}
    (C : MonoCircuit (Fin L) s) (hc : C.Computes (padded mk order ports)) :
    RectDAG (E → Q) (E → Q → Bool) W
      (fun x y => Tseitin (mk A) charge (fun i => y i (x i))) (L + s) := by
  classical
  letI : Nonempty (Port V I W Q d) := ⟨.inr (Classical.arbitrary W,
    fun _ => Classical.arbitrary Q)⟩
  let readPort : Fin L → Port V I W Q d := Function.invFun ports
  have left (p : Port V I W Q d) : readPort (ports p) = p :=
    Function.leftInverse_invFun ports.injective p
  let Y := fun (x : E → Q) (i : Fin L) =>
    pack mk order A charge hd (SpanGame.yes (mk A) x) (readPort i)
  let N := fun (y : E → Q → Bool) (i : Fin L) =>
    pack mk order A charge hd (SpanGame.no (mk A) charge y) (readPort i)
  have hy (x : E → Q) : padded mk order ports (Y x) := by
    unfold padded
    simpa only [Y,left] using (pack_iff mk order A charge hd _).mpr
      (SpanGame.positive (mk A) charge even odd x)
  have hn (y : E → Q → Bool) : ¬padded mk order ports (N y) := by
    unfold padded
    simpa only [N,left] using mt (pack_iff mk order A charge hd _).mp
      (SpanGame.negative (mk A) charge y)
  let out : Port V I W Q d → W := Sum.elim (fun _ => Classical.arbitrary W) Prod.fst
  have conflict (i : Fin L) (x : E → Q) (y : E → Q → Bool) (h : Y x i) (h' : ¬ N y i) :
      Tseitin (mk A) charge (fun i => y i (x i)) (out (readPort i)) := by
    unfold Y at h
    unfold N at h'
    cases e : readPort i with
    | inl p =>
      rw [e] at h h'
      exact False.elim (h' h)
    | inr t =>
      rw [e] at h h'
      exact SpanGame.conflict (mk A) charge (rowPort (mk A) order hd t) x y h h'
  have D := C.rectangles hc Y N hy hn
      (fun x y => Tseitin (mk A) charge (fun i => y i (x i)))
      (fun i => out (readPort i)) conflict
  simpa only [Fintype.card_fin] using D

/-- Canonical arithmetic layout for the two rails per parameter,
then the local tables. The values in a table are indexed in base q. -/
def layout {n b q d : ℕ} :
    Port (Fin n) (Fin b × Fin n) (Fin n × Fin n) (Fin q) d ≃
      Fin ((n*(b*n)+n*n)*2+(n*n)*q^d) := by
  let incidence : Fin n × (Fin b × Fin n) ≃ Fin (n*(b*n)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let param := (Equiv.sumCongr incidence (finProdFinEquiv (m := n) (n := n))).trans finSumFinEquiv
  exact (Equiv.sumCongr
    ((Equiv.prodCongr param finTwoEquiv.symm).trans finProdFinEquiv)
    ((Equiv.prodCongr finProdFinEquiv finFunctionFinEquiv).trans finProdFinEquiv)).trans
    finSumFinEquiv


section Decode
variable [Fintype I] (z : Port V I W Q d → Prop) [DecidablePred z]

/-- Decode the graph and the charges from the true rails. -/
def graphOf (v : V) : Finset I :=
  Finset.univ.filter fun i => z (.inl (.inl (v,i),true))

def chargeOf (w : W) : ZMod 2 :=
  if z (.inl (.inr w,true)) then 1 else 0

omit [DecidableEq Q] in
lemma rails_decode (r : V × I ⊕ W) :
    rails (graphOf z) (chargeOf z) r = decide (z (.inl (r,true))) := by
  rcases r with ⟨v,i⟩ | w
  · simp [rails,graphOf]
  · by_cases h : z (.inl (.inr w,true)) <;> simp [rails,chargeOf,h]

/-- Evaluating the function needs no search over instances. Check pairs
of rails, decode one graph, check the degree cap, and use one span test. -/
theorem accepts_iff_decode (mk : (V → Finset I) → W → Finset E) (order : E ↪ ℕ) :
    accepts mk order z ↔
      (∃ r, z (.inl (r,true)) ∧ z (.inl (r,false))) ∨
      (∀ r, z (.inl (r,true)) ∨ z (.inl (r,false))) ∧
      ∃ hd : ∀ w, (mk (graphOf z) w).card ≤ d, SpanGame.accepts (mk (graphOf z))
        (chargeOf z) (data (mk (graphOf z)) order hd z) := by
  constructor
  · rintro (h|⟨A,c,hd,hr,h⟩)
    · exact Or.inl h
    by_cases hdbl : ∃ r, z (.inl (r,true)) ∧ z (.inl (r,false))
    · exact Or.inl hdbl
    have heq : rails A c = rails (graphOf z) (chargeOf z) := by
      funext r
      rw [rails_decode]
      have hr' := hr r
      cases e : rails A c r
      · rw [e] at hr'
        simp [show ¬ z (.inl (r,true)) from fun ht => hdbl ⟨r,ht,hr'⟩]
      · rw [e] at hr'
        simp [hr']
    obtain ⟨rfl,rfl⟩ := rails_inj _ _ _ _ heq
    refine Or.inr ⟨?_,hd,h⟩
    intro r
    have hr' := hr r
    cases e : rails (graphOf z) (chargeOf z) r <;> rw [e] at hr'
    · exact Or.inr hr'
    · exact Or.inl hr'
  · rintro (h|⟨h,hd,ha⟩)
    · exact Or.inl h
    refine Or.inr ⟨graphOf z,chargeOf z,hd,?_,ha⟩
    intro r
    rw [rails_decode]
    by_cases ht : z (.inl (r,true))
    · simp [ht]
    · simpa [ht] using (h r).resolve_left ht

end Decode
end PCL.Uniform
