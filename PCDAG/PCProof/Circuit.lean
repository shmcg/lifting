import PCProof.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The monotone span function and its rectangle DAG reduction

A bit of the input enables the vector indexed by a vertex and one address
per incident edge. Alice's positive assignment selects a coherent address
for each edge. Bob's negative assignment selects exactly the vectors in
the kernel of a linear test whose value on the target is one.
-/

namespace PCL

open Finset

/-- Monotone circuit in topological order. The first |J| nodes are input
ports, one per input. Every remaining node is a constant or a fan-in-two
AND or OR of two earlier nodes. Sharing an earlier node costs nothing. -/
structure MonoCircuit (J : Type) [Fintype J] (s : ℕ) where
  eval : Fin (Fintype.card J + s) → (J → Prop) → Prop
  root : Fin (Fintype.card J + s)
  ports : Fin (Fintype.card J) ≃ J
  input : ∀ i : Fin (Fintype.card J), ∀ z, eval (Fin.castAdd s i) z ↔ z (ports i)
  gate : ∀ v : Fin (Fintype.card J + s), Fintype.card J ≤ v.val →
    (∃ b : Prop, ∀ z, eval v z ↔ b) ∨
    ∃ u w, u < v ∧ w < v ∧
    ((∀ z, eval v z ↔ eval u z ∧ eval w z) ∨
     (∀ z, eval v z ↔ eval u z ∨ eval w z))

def MonoCircuit.Computes {J : Type} [Fintype J] {s : ℕ}
    (C : MonoCircuit J s) (f : (J → Prop) → Prop) : Prop :=
  ∀ z, C.eval C.root z ↔ f z

/-- Karchmer--Wigderson reduction. A separating gate is a rectangle,
and at AND/OR the two predecessor rectangles cover it. -/
noncomputable def MonoCircuit.rectangles {J X Y Z : Type} [Fintype J] [Nonempty Z] {s : ℕ}
    (C : MonoCircuit J s) {f : (J → Prop) → Prop} (hc : C.Computes f)
    (P : X → J → Prop) (N : Y → J → Prop)
    (pos : ∀ x, f (P x)) (neg : ∀ y, ¬f (N y))
    (R : X → Y → Z → Prop) (out : J → Z)
    (witness : ∀ i x y, P x i → ¬N y i → R x y (out i)) :
    RectDAG X Y Z R (Fintype.card J + s) where
  A v := {x | C.eval v (P x)}
  B v := {y | ¬C.eval v (N y)}
  root := C.root
  rootA := by
    ext x
    exact iff_of_true ((hc _).mpr (pos x)) (Set.mem_univ x)
  rootB := by
    ext y
    exact iff_of_true (fun h => neg y ((hc _).mp h)) (Set.mem_univ y)
  step v := by
    by_cases hv : v.val < Fintype.card J
    · let i : Fin (Fintype.card J) := ⟨v.val, hv⟩
      have he : v = Fin.castAdd s i := Fin.ext rfl
      rw [he]
      left
      refine ⟨out (C.ports i), ?_⟩
      intro x hx y hy
      exact witness _ _ _ ((C.input i _).mp hx) (fun h => hy ((C.input i _).mpr h))
    rcases C.gate v (le_of_not_gt hv) with ⟨b,hb⟩ | ⟨u,w,hu,hw,h⟩
    · left
      obtain ⟨z⟩ := ‹Nonempty Z›
      refine ⟨z, ?_⟩
      intro x hx y hy
      exact False.elim (hy ((hb _).mpr ((hb _).mp hx)))
    right
    refine ⟨u,w,hu,hw,?_⟩
    intro x hx y hy
    change C.eval v (P x) at hx
    change ¬C.eval v (N y) at hy
    rcases h with h | h
    · obtain ⟨hx₁,hx₂⟩ := (h _).mp hx
      by_cases h' : C.eval u (N y)
      · exact Or.inr ⟨hx₂, fun hw' => hy ((h _).mpr ⟨h',hw'⟩)⟩
      · exact Or.inl ⟨hx₁,h'⟩
    · rcases (h _).mp hx with hx' | hx'
      · exact Or.inl ⟨hx',fun hu' => hy ((h _).mpr (Or.inl hu'))⟩
      · exact Or.inr ⟨hx',fun hw' => hy ((h _).mpr (Or.inr hw'))⟩

namespace SpanGame

variable {I V Q : Type} [Fintype I] [Fintype V] [Fintype Q]
  [DecidableEq I] [DecidableEq V] [DecidableEq Q]

/-- Each input port supplies one local address pattern. -/
abbrev Port (star : V → Finset I) (Q : Type) := Σ v : V, ↥(star v) → Q

/-- The extra coordinate (none) is the target direction. -/
abbrev Vec (I Q : Type) := Option (I × Q) → ZMod 2

def target : Vec I Q
  | none => 1
  | some _ => 0

def row (star : V → Finset I) (charge : V → ZMod 2) (p : Port star Q) : Vec I Q
  | none => charge p.1
  | some (i,j) => if h : i ∈ star p.1 then (if p.2 ⟨i,h⟩ = j then 1 else 0) else 0

def accepts (star : V → Finset I) (charge : V → ZMod 2) (z : Port star Q → Prop) : Prop :=
  target ∈ Submodule.span (ZMod 2) (row star charge '' {p | z p})

omit [Fintype I] [Fintype V] [Fintype Q] [DecidableEq V] in
theorem monotone (star : V → Finset I) (charge : V → ZMod 2) :
    Monotone (accepts (Q := Q) star charge) := by
  intro z z' h
  show accepts star charge z → accepts star charge z'
  exact fun hz => Submodule.span_mono (Set.image_mono (show {i | z i} ⊆ {i | z' i}
    from fun i hi => h i hi)) hz

omit [Fintype I] [DecidableEq V] [DecidableEq Q] in
theorem length_eq (star : V → Finset I) :
    Fintype.card (Port star Q) = ∑ v, Fintype.card Q ^ (star v).card := by
  simp [Port, Fintype.card_sigma]

omit [Fintype I] [DecidableEq V] [DecidableEq Q] in
theorem length_bound (star : V → Finset I) [Nonempty Q] {d : ℕ}
    (hd : ∀ v, (star v).card ≤ d) :
    Fintype.card (Port star Q) ≤ Fintype.card V * Fintype.card Q ^ d := by
  rw [length_eq]
  calc
    _ ≤ ∑ _v : V, Fintype.card Q ^ d := by
      exact Finset.sum_le_sum (fun v _ => Nat.pow_le_pow_right Fintype.card_pos (hd v))
    _ = _ := by simp

def selected (star : V → Finset I) (x : I → Q) (v : V) : Port star Q :=
  ⟨v, fun i => x i.val⟩

def yes (star : V → Finset I) (x : I → Q) (p : Port star Q) : Prop :=
  p = selected star x p.1

omit [Fintype I] [Fintype Q] [DecidableEq V] in
theorem selected_sum (star : V → Finset I) (charge : V → ZMod 2)
    (even : ∀ i, (∑ v, if i ∈ star v then (1 : ZMod 2) else 0) = 0)
    (odd : ∑ v, charge v = 1) (x : I → Q) :
    ∑ v, row star charge (selected star x v) = target := by
  funext p
  rw [Finset.sum_apply]
  rcases p with _|⟨i,j⟩
  · exact odd
  · by_cases h : x i = j
    · simpa [row,selected,h,target] using even i
    · simp [row,selected,h,target]

omit [Fintype I] [Fintype Q] [DecidableEq V] in
theorem positive (star : V → Finset I) (charge : V → ZMod 2)
    (even : ∀ i, (∑ v, if i ∈ star v then (1 : ZMod 2) else 0) = 0)
    (odd : ∑ v, charge v = 1) (x : I → Q) :
    accepts star charge (yes star x) := by
  unfold accepts
  rw [← selected_sum star charge even odd x]
  apply Submodule.sum_mem
  intro v _
  exact Submodule.subset_span ⟨selected star x v, rfl, rfl⟩

/-- Pair with the ordinary (non-target) coordinates of Bob's bit table. -/
def reads (y : I → Q → Bool) (u : Vec I Q) : ZMod 2 :=
  ∑ i, ∑ j, if y i j then u (some (i,j)) else 0

def no (star : V → Finset I) (charge : V → ZMod 2) (y : I → Q → Bool)
    (p : Port star Q) : Prop :=
  reads y (row star charge p) = row star charge p none

omit [Fintype V] [DecidableEq V] in
theorem negative (star : V → Finset I) (charge : V → ZMod 2) (y : I → Q → Bool) :
    ¬accepts star charge (no star charge y) := by
  intro h
  have h' : reads y (target : Vec I Q) = (target : Vec I Q) none := by
    refine Submodule.span_induction (p := fun u _ => reads y u = u none)
      ?_ ?_ ?_ ?_ h
    · rintro _ ⟨p,hp,rfl⟩
      exact hp
    · simp [reads]
    · intro u v _ _ hu hv
      rw [Pi.add_apply, ← hu, ← hv]
      unfold reads
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases hy : y i j <;> simp
    · intro k u _ hu
      rw [Pi.smul_apply, ← hu]
      unfold reads
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases hy : y i j <;> simp
  simp [target,reads] at h'

omit [Fintype V] [DecidableEq V] in
theorem read_selected (star : V → Finset I) (charge : V → ZMod 2)
    (y : I → Q → Bool) (x : I → Q) (v : V) :
    reads y (row star charge (selected star x v)) =
      ∑ i ∈ star v, if y i (x i) then (1 : ZMod 2) else 0 := by
  unfold reads
  rw [← Fintype.sum_extend_by_zero (star v)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ star v
  · rw [if_pos hi, Fintype.sum_eq_single (x i)]
    · simp [row, selected, hi]
    intro j hj
    simp [row, selected, hi, Ne.symm hj]
  · simp [row, selected, hi]

omit [Fintype V] [DecidableEq V] in
theorem conflict (star : V → Finset I) (charge : V → ZMod 2)
    (p : Port star Q) (x : I → Q) (y : I → Q → Bool)
    (hx : yes star x p) (hy : ¬no star charge y p) :
    Tseitin star charge (fun i => y i (x i)) p.1 := by
  intro heq
  apply hy
  unfold no
  rw [show p = selected star x p.1 from hx, read_selected]
  exact heq

/-- A circuit for the binary span function yields a DAG for the lifted
Tseitin search, with exactly one vertex per gate or input. -/
noncomputable def asDag [Nonempty V] (star : V → Finset I) (charge : V → ZMod 2)
    (even : ∀ i, (∑ v, if i ∈ star v then (1 : ZMod 2) else 0) = 0)
    (odd : ∑ v, charge v = 1)
    {s : ℕ} (C : MonoCircuit (Port star Q) s) (hc : C.Computes (accepts star charge)) :
    RectDAG (I → Q) (I → Q → Bool) V
      (fun x y => Tseitin star charge (fun i => y i (x i)))
      (Fintype.card (Port star Q) + s) :=
  C.rectangles hc (yes star) (no star charge)
    (positive star charge even odd) (negative star charge)
    (fun x y => Tseitin star charge (fun i => y i (x i))) Sigma.fst (conflict star charge)

end SpanGame
end PCL
