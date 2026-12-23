import PCProof.PCTransfer

/-!
# From an Index DAG to the projected side certificates

We pull back through the crossed Index gadget and fix the shares and
addresses on each side. The chosen edges survive both operations. Given
a good list of physical cubes in each projected section, the only span
relations used in `PCAll.index_of_witnesses` are the full root and the
three possible covers by the two designated children on each side.
-/

namespace PCAll
open PCL Finset
open scoped Classical
noncomputable section

variable {I Q Z A : Type} {s D : ℕ} {R : (I → Bool) → Z → Prop}
variable {K : Type} [Field K]

abbrev Table (I Q : Type) := I × Q → Bool
abbrev Letter (Q : Type) := Bool × Q × (Q → Bool)

def crossed (x y : Letter Q) : Bool :=
  if x.1 = y.1 then x.2.2 y.2.1 else y.2.2 x.2.1

/-- The owner is the player whose table supplies the output bit. -/
structure Draw (I Q : Type) where
  shareA : I → Bool
  shareB : I → Bool
  addressA : I → Q
  addressB : I → Q

def Draw.owner (d : Draw I Q) (i : I) : Bool := decide (d.shareA i = d.shareB i)

def read (a : I → Q) (u : Table I Q) : I → Bool := fun i => u (i,a i)

def leftInput (e : Letter Q ≃ A) (d : Draw I Q) (u : Table I Q) (i : I) : A :=
  e (d.shareA i,d.addressA i,fun j => u (i,j))

def rightInput (e : Letter Q ≃ A) (d : Draw I Q) (v : Table I Q) (i : I) (x : A) : Bool :=
  crossed (e.symm x) (d.shareB i,d.addressB i,fun j => v (i,j))

theorem selected (e : Letter Q ≃ A) (d : Draw I Q) (u v : Table I Q) :
    (fun i => rightInput e d v i (leftInput e d u i)) =
      merge d.owner (read d.addressB u) (read d.addressA v) := by
  funext i
  simp [rightInput,leftInput,crossed,merge,Draw.owner,read]

abbrev Index (A : Type) (R : (I → Bool) → Z → Prop) (s : ℕ) :=
  RectDAG (I → A) (I → A → Bool) Z (fun x y => R (fun i => y i (x i))) s

/-- Restrict the two parties independently after fixing local symbols. -/
def restrictIndex (P : Index A R s) (e : Letter Q ≃ A) (d : Draw I Q) :
    RectDAG (Table I Q) (Table I Q) Z
      (fun u v => R (merge d.owner (read d.addressB u) (read d.addressA v))) s where
  A i := leftInput e d ⁻¹' P.A i
  B i := rightInput e d ⁻¹' P.B i
  root := P.root
  rootA := by rw [P.rootA]; rfl
  rootB := by rw [P.rootB]; rfl
  step := by
    intro i
    rcases P.step i with ⟨a,ha⟩ | ⟨j,k,hj,hk,h⟩
    · left
      refine ⟨a, fun x hx y hy => ?_⟩
      rw [← selected]
      exact ha _ hx _ hy
    · exact .inr ⟨j,k,hj,hk,fun _ hx _ hy => h _ hx _ hy⟩

def Edges.restrict {P : Index A R s} (E : Edges P) (e : Letter Q ≃ A) (d : Draw I Q) :
    Edges (restrictIndex P e d) where
  first := E.first
  second := E.second
  step := by
    intro i
    rcases E.step i with ⟨h,a,ha⟩ | ⟨hj,hk,h⟩
    · left
      refine ⟨h,a,fun x hx y hy => ?_⟩
      rw [← selected]
      exact ha _ hx _ hy
    · exact .inr ⟨hj,hk,fun _ hx _ hy => h _ hx _ hy⟩

/-- Literal products in the physical projection onto a mask. -/
def Contained (mask : Finset (I × Q)) (B : Set (Table I Q)) (p : Term (I × Q)) : Prop :=
  p.1 ⊆ mask ∧ ∀ y, Fits p y → ∃ z ∈ B, ∀ i ∈ mask, z i = y i

variable [Fintype I] [DecidableEq I] [DecidableEq Q]

def project (owns : I → Prop) (a : I → Q) (p : Term (I × Q)) : Term I :=
  (univ.filter (fun i => owns i ∧ (i,a i) ∈ p.1),read a p.2)

theorem projected_width (owns : I → Prop) (a : I → Q) (p : Term (I × Q)) :
    (project owns a p).1.card ≤ p.1.card := by
  apply card_le_card_of_injOn (fun i => (i,a i))
  · exact fun _ hi => (mem_filter.mp hi).2.2
  · exact fun _ _ _ _ h => congrArg Prod.fst h

theorem projected_realize {mask : Finset (I × Q)} {B : Set (Table I Q)}
    {p : Term (I × Q)} {owns : I → Prop} {a : I → Q}
    (hm : ∀ i, owns i → (i,a i) ∈ mask) (hc : Contained mask B p)
    (z : I → Bool) (hz : Fits (project owns a p) z) :
    ∃ x ∈ B, ∀ i, owns i → read a x i = z i := by
  let y : Table I Q := fun j => if j ∈ p.1 then p.2 j else z j.1
  have hy : Fits p y := fun j hj => if_pos hj
  obtain ⟨x,hx,he⟩ := hc.2 y hy
  refine ⟨x,hx,fun i hi => ?_⟩
  rw [read,he _ (hm i hi)]
  by_cases h : (i,a i) ∈ p.1
  · exact (if_pos h).trans (hz i (mem_filter.mpr ⟨mem_univ _,hi,h⟩)).symm
  · exact if_neg h

/-- The data fixed before the final thinning on a single side. -/
structure Lists (B : Fin s → Set (Table I Q)) (r : ℕ) where
  mask : Finset (I × Q)
  physical : Fin s → Set (Term (I × Q))
  narrow : ∀ v, ∀ p ∈ physical v, p.1.card ≤ r
  sound : ∀ v, ∀ p ∈ physical v, Contained mask (B v) p

variable {r : ℕ} {B : Fin s → Set (Table I Q)} {root : Fin s}
  {u w : Fin s → Fin s} {owns : I → Prop} {a : I → Q}

def Lists.logical (L : Lists B r) (owns : I → Prop) (a : I → Q) (v : Fin s) :
    Set (Term I) := project owns a '' L.physical v

/-- The one-side conditions of the simultaneous cover lemma. -/
structure Success (K : Type) [Field K] (D : ℕ)
    (L : Lists B r) (root : Fin s) (u w : Fin s → Fin s) (owns : I → Prop) (a : I → Q) : Prop where
  used : ∀ i, owns i → (i,a i) ∈ L.mask
  requests : ∀ v, u v < v →
    Requests K D (B v) (B (u v)) (B (w v))
      (L.logical owns a v) (L.logical owns a (u v)) (L.logical owns a (w v))
  full : (1 : (I → Bool) → K) ∈ spanTerms K D (L.logical owns a root)

def Lists.toSide (L : Lists B r) (hr : r ≤ D) (h : Success K D L root u w owns a) :
    Side K D B root u w owns (read a) where
  terms := L.logical owns a
  small := by
    rintro v _ ⟨p,hp,rfl⟩
    exact (projected_width _ _ p).trans ((L.narrow v p hp).trans hr)
  realize := by
    rintro v _ ⟨p,hp,rfl⟩
    exact projected_realize h.used (L.sound v p hp)
  requests := h.requests
  full := h.full

/-- Conclusion of the probabilistic step. The two sides share a single
draw, but their masks may be different. -/
def Witnesses (K : Type) [Field K] (P : Index A R s) (E : Edges P)
    (e : Letter Q ≃ A) (r D : ℕ) : Prop :=
  ∃ d : Draw I Q,
    (∃ L : Lists (restrictIndex P e d).A r,
      Success K D L P.root E.first E.second (fun i => d.owner i = true) d.addressB) ∧
    (∃ M : Lists (restrictIndex P e d).B r,
      Success K D M P.root E.first E.second (fun i => d.owner i = false) d.addressA)

theorem index_of_witnesses (P : Index A R s) (E : Edges P)
    (e : Letter Q ≃ A) (hr : r ≤ D) (h : Witnesses K P E e r D) :
    PolynomialCalculus K R (2 * D) 1 := by
  obtain ⟨d,⟨L,hL⟩,⟨M,hM⟩⟩ := h
  exact assemble (restrictIndex P e d) (E.restrict e d) (L.toSide hr hL) (M.toSide hr hM)

def encoding (m : ℕ) : Letter (Fin m) ≃ Fin (2 * m * 2^m) :=
  Fintype.equivFinOfCardEq (by simp [Letter,Fintype.card_prod,mul_assoc])

/-- Parameters of Theorem 1. No assumption on the ratio of the degree
to the number of input bits is used by the deterministic simulation. -/
theorem simulate (m t : ℕ) (P : Index (Fin (2 * m * 2^m)) R s)
    (E : Edges P) (h : Witnesses K P E (encoding m) (16 * t) (8 * (16 * t))) :
    PolynomialCalculus K R (256 * t) 1 := by
  have h' := index_of_witnesses P E (encoding m)
    (show 16 * t ≤ 8 * (16 * t) by omega) h
  rwa [show 2 * (8 * (16 * t)) = 256 * t by omega] at h'

end
end PCAll
