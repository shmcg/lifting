module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Local gadget reductions

The alphabet on either side is arbitrary. A restriction selects one entry of
the row alphabet and one of the column alphabet independently. The final
theorem produces, for every admissible pad, two local maps into words of
length n. The choice of whether to reverse the weight profile is shared by
all pads, all lengths and all profiles.
-/

namespace PHCC

variable {X Y : Type*}

/-- Both parties can change the output while the other input is fixed. -/
def DependsOnBoth (g : X → Y → Bool) : Prop :=
  (∃ x x' y, g x y ≠ g x' y) ∧ (∃ x y y', g x y ≠ g x y')

def IsXorGadget (g : X → Y → Bool) : Prop :=
  ∃ (a : X → Bool) (b : Y → Bool), ∀ x y, g x y = (a x ^^ b y)

def EvenSubtables (g : X → Y → Bool) : Prop :=
  ∀ x x' y y', g x y = (g x y' ^^ (g x' y ^^ g x' y'))

theorem xor_iff_even_subtables (g : X → Y → Bool) (h : DependsOnBoth g) :
    IsXorGadget g ↔ EvenSubtables g := by
  constructor
  · rintro ⟨a, b, hab⟩ x x' y y'
    simp only [hab]
    exact (show ∀ p q r s : Bool, (p ^^ r) = ((p ^^ s) ^^ ((q ^^ r) ^^ (q ^^ s)))
      from by decide) _ _ _ _
  · intro he
    obtain ⟨x₀, _, y₀, _⟩ := h.1
    exact ⟨fun x => g x y₀, fun y => g x₀ y ^^ g x₀ y₀, fun x y => he x x₀ y y₀⟩

private theorem ontoBits {a : X → Bool} {x x' : X} (h : a x ≠ a x') :
    ∃ u : Bool → X, ∀ i, a (u i) = i := by
  refine ⟨fun i => if a x = i then x else x', ?_⟩
  intro i
  dsimp only
  split
  · assumption
  · rename_i hn
    exact (show ∀ p q r : Bool, p ≠ q → p ≠ r → q = r from by decide) _ _ _ h hn

theorem xor_restriction (g : X → Y → Bool) (h : DependsOnBoth g) (hx : IsXorGadget g) :
    ∃ (u : Bool → X) (v : Bool → Y), ∀ i j, g (u i) (v j) = (i ^^ j) := by
  obtain ⟨a, b, hab⟩ := hx
  obtain ⟨⟨x, x', y₀, hr⟩, ⟨x₀, y, y', hc⟩⟩ := h
  have ha : a x ≠ a x' := by
    intro he
    exact hr (by rw [hab, hab, he])
  have hb : b y ≠ b y' := by
    intro he
    exact hc (by rw [hab, hab, he])
  obtain ⟨u, hu⟩ := ontoBits ha
  obtain ⟨v, hv⟩ := ontoBits hb
  exact ⟨u, v, fun i j => by rw [hab, hu, hv]⟩

/-- Entries in row-major order. -/
private def gadgetTable (a b c d i j : Bool) : Bool :=
  if i then (if j then d else c) else (if j then b else a)

/-- In an odd 2-by-2 table, row and column swaps move the unique
minority bit to (true,true). -/
private theorem oddTable : ∀ a b c d : Bool, a ≠ (b ^^ (c ^^ d)) →
    ∃ r s e : Bool, ∀ i j : Bool,
      (gadgetTable a b c d (i ^^ r) (j ^^ s) ^^ e) = (i && j) := by
  decide

theorem and_restriction (g : X → Y → Bool) (h : DependsOnBoth g) (hx : ¬IsXorGadget g) :
    ∃ (e : Bool) (u : Bool → X) (v : Bool → Y),
      ∀ i j, (g (u i) (v j) ^^ e) = (i && j) := by
  have hn : ¬EvenSubtables g := fun he => hx ((xor_iff_even_subtables g h).mpr he)
  unfold EvenSubtables at hn
  simp only [not_forall] at hn
  obtain ⟨x, x', y, y', ho⟩ := hn
  obtain ⟨r, s, e, he⟩ := oddTable _ _ _ _ ho
  have ht (i j : Bool) :
      g (if i then x' else x) (if j then y' else y) =
        gadgetTable (g x y) (g x y') (g x' y) (g x' y') i j := by
    cases i <;> cases j <;> rfl
  exact ⟨e, fun i => if i ^^ r then x' else x, fun j => if j ^^ s then y' else y,
    fun i j => by rw [ht]; exact he i j⟩

theorem gadget_dichotomy (g : X → Y → Bool) (h : DependsOnBoth g) :
    (IsXorGadget g ∧ ∃ (u : Bool → X) (v : Bool → Y), ∀ i j, g (u i) (v j) = (i ^^ j)) ∨
    (¬IsXorGadget g ∧ ∃ (e : Bool) (u : Bool → X) (v : Bool → Y),
      ∀ i j, (g (u i) (v j) ^^ e) = (i && j)) := by
  by_cases hx : IsXorGadget g
  · exact Or.inl ⟨hx, xor_restriction g h hx⟩
  · exact Or.inr ⟨hx, and_restriction g h hx⟩

/-- The distances between 000, 110 and 100, 001 are 1,1,1,3. -/
theorem xor_triple (x y : Bool) :
    (x ^^ !y).toNat + ((x ^^ false).toNat + (false ^^ y).toNat) =
      1 + 2 * (x && y).toNat := by
  cases x <;> cases y <;> rfl

def bitOverlap {m : ℕ} (x y : Fin m → Bool) : ℕ :=
  ∑ i, (x i && y i).toNat

def gadgetWeight {ι : Type} [Fintype ι] (g : X → Y → Bool) (x : ι → X) (y : ι → Y) : ℕ :=
  ∑ i, (g (x i) (y i)).toNat

theorem xor_triples_weight {m : ℕ} (x y : Fin m → Bool) :
    gadgetWeight Bool.xor (Sum.elim x (Sum.elim x (fun _ : Fin m => false)))
      (Sum.elim (fun i => !y i) (Sum.elim (fun _ => false) y)) =
      m + 2 * bitOverlap x y := by
  have he := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun i _ => xor_triple (x i) (y i))
  simpa [gadgetWeight, Fintype.sum_sum_type, Finset.sum_add_distrib,
    bitOverlap, Finset.mul_sum] using he

private theorem padWords {ι : Type} [Fintype ι] {n k : ℕ}
    (g : X → Y → Bool) (x₀ x₁ : X) (y₀ y₁ : Y)
    (h₀ : g x₀ y₀ = false) (h₁ : g x₁ y₁ = true) (h : Fintype.card ι + k ≤ n) :
    ∃ (A : (ι → X) → Fin n → X) (B : (ι → Y) → Fin n → Y),
      ∀ x y, gadgetWeight g (A x) (B y) = gadgetWeight g x y + k := by
  let z := n - (Fintype.card ι + k)
  let e : (ι ⊕ (Fin k ⊕ Fin z)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; unfold z; omega)
  refine ⟨fun x i => Sum.elim x (Sum.elim (fun _ => x₁) (fun _ => x₀)) (e.symm i),
          fun y i => Sum.elim y (Sum.elim (fun _ => y₁) (fun _ => y₀)) (e.symm i), ?_⟩
  intro x y
  unfold gadgetWeight
  rw [← e.sum_comp]
  simp [Fintype.sum_sum_type, h₀, h₁]

/-- One choice of stride and global output flip works for all admissible pads. -/
theorem gadget_padded_reduction (g : X → Y → Bool) (h : DependsOnBoth g) :
    ∃ (s : ℕ) (e : Bool), (s = 1 ∨ s = 2) ∧ (s = 2 ↔ IsXorGadget g) ∧
    ∀ m n j : ℕ, m ≤ j → j + 2*m ≤ n →
      ∃ (A : (Fin m → Bool) → Fin n → X) (B : (Fin m → Bool) → Fin n → Y),
        ∀ x y, gadgetWeight (fun u v => g u v ^^ e) (A x) (B y) =
          j + s * bitOverlap x y := by
  rcases gadget_dichotomy g h with ⟨hx,u,v,hu⟩ | ⟨hx,e,u,v,hu⟩
  · refine ⟨2, false, Or.inr rfl, iff_of_true rfl hx, ?_⟩
    intro m n j lo hi
    obtain ⟨A,B,hab⟩ := padWords (ι := Fin m ⊕ (Fin m ⊕ Fin m)) (n := n) (k := j-m)
      g (u false) (u true) (v false) (v false) (hu false false) (hu true false)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    refine ⟨fun x => A (u ∘ (Sum.elim x (Sum.elim x (fun _ => false)))),
            fun y => B (v ∘ (Sum.elim (fun i => !y i) (Sum.elim (fun _ => false) y))), ?_⟩
    intro x y
    simp only [Bool.xor_false, hab]
    have he := xor_triples_weight x y
    simp only [gadgetWeight, Function.comp_apply, hu] at he ⊢
    rw [he]
    omega
  · refine ⟨1, e, Or.inl rfl, iff_of_false (by decide) hx, ?_⟩
    intro m n j _ hi
    obtain ⟨A,B,hab⟩ := padWords (ι := Fin m) (n := n) (k := j)
      (fun a b => g a b ^^ e) (u false) (u true) (v false) (v true) (hu false false) (hu true true)
      (by rw [Fintype.card_fin]; omega)
    exact ⟨fun x => A (u ∘ x), fun y => B (v ∘ y), fun x y => by
      rw [hab]; simp [gadgetWeight, bitOverlap, hu, Nat.add_comm]⟩

end PHCC

namespace PHCC

theorem and_dep : DependsOnBoth Bool.and :=
  ⟨⟨false,true,true,by decide⟩,⟨true,false,true,by decide⟩⟩

theorem and_type : 1 = 2 ↔ IsXorGadget Bool.and := by
  constructor
  · intro h; omega
  · intro h
    have e := (xor_iff_even_subtables Bool.and and_dep).mp h false true false true
    exact absurd e (by decide)

end PHCC

namespace PHCC
/-- All leaves are arbitrary rectangles. p = 0 disables modular gates.
Width is a fan-in bound, depth is an upper bound. At fixed depth, this
is polynomially equivalent to bounding the total number of gates. -/
inductive RC {X Y : Type} (p W : ℕ) : ℕ → (X → Y → Bool) → Prop
  | rect (d : ℕ) (u : X → Bool) (v : Y → Bool) : RC p W d (fun x y => u x && v y)
  | neg {d : ℕ} {f : X → Y → Bool} : RC p W d f → RC p W (d+1) (fun x y => !(f x y))
  | conj {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W)
      (f : ι → X → Y → Bool) (hs : ∀ i, RC p W d (f i)) :
      RC p W (d+1) (fun x y => decide (∀ i, f i x y = true))
  | modp {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W) (hp : p ≠ 0)
      (f : ι → X → Y → Bool) (hs : ∀ i, RC p W d (f i)) :
      RC p W (d+1) (fun x y => decide ((∑ i, (f i x y).toNat) % p = 0))
  | pad {d : ℕ} {f : X → Y → Bool} : RC p W d f → RC p W (d+1) f

def Lift {X Y : Type} (g : X → Y → Bool) (F : ℕ → Bool) (n : ℕ)
    (x : Fin n → X) (y : Fin n → Y) : Bool := F (gadgetWeight g x y)

def Central (F : ℕ → Bool) (n u q : ℕ) : Prop :=
  ∀ j, u ≤ j → j + q + u ≤ n → F j = F (j+q)
end PHCC

namespace PHCC

/-- Ordinary circuits whose only nonconstant leaves are input bits. -/
inductive QC {n : ℕ} (p W : ℕ) : ℕ → ((Fin n → Bool) → Bool) → Prop
  | input (d : ℕ) (i : Fin n) : QC p W d (fun x => x i)
  | const (d : ℕ) (b : Bool) : QC p W d (fun _ => b)
  | neg {d : ℕ} {f : (Fin n → Bool) → Bool} : QC p W d f → QC p W (d+1) (fun x => !(f x))
  | conj {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W)
      (f : ι → (Fin n → Bool) → Bool) (hs : ∀ i, QC p W d (f i)) :
      QC p W (d+1) (fun x => decide (∀ i, f i x = true))
  | modp {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W) (hp : p ≠ 0)
      (f : ι → (Fin n → Bool) → Bool) (hs : ∀ i, QC p W d (f i)) :
      QC p W (d+1) (fun x => decide ((∑ i, (f i x).toNat) % p = 0))
  | pad {d : ℕ} {f : (Fin n → Bool) → Bool} : QC p W d f → QC p W (d+1) f

def queryLift (F : ℕ → Bool) (n : ℕ) (x : Fin n → Bool) := F (∑ i, (x i).toNat)

namespace QC
open Finset
variable {p W d n u q : ℕ}

theorem up {f : (Fin n → Bool) → Bool} {e : ℕ} (h : QC p W d f) (he : d ≤ e) :
    QC p W e f := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact QC.pad ih

theorem both {f g : (Fin n → Bool) → Bool} (hw : 2 ≤ W)
    (hf : QC p W d f) (hg : QC p W d g) :
    QC p W (d+1) (fun x => f x && g x) := by
  let z := fun i : Bool => if i then f else g
  have hz : ∀ i, QC p W d (z i) := by
    intro i
    cases i
    · exact hg
    · exact hf
  have h := QC.conj (by simpa using hw : Fintype.card Bool ≤ W) z hz
  convert h using 1
  funext x
  simp [z, and_comm]

theorem anyOf {ι : Type} [Fintype ι] (hw : Fintype.card ι ≤ W)
    (f : ι → (Fin n → Bool) → Bool) (hf : ∀ i, QC p W d (f i)) :
    QC p W (d+3) (fun x => decide (∃ i, f i x = true)) := by
  have h := QC.neg (QC.conj hw (fun i x => !(f i x)) (fun i => QC.neg (hf i)))
  convert h using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp

theorem test {f : (Fin n → Bool) → Bool} (hf : QC p W d f) (b : Bool) :
    QC p W (d+1) (fun x => decide (f x = b)) := by
  cases b
  · simpa using QC.neg hf
  · simpa using QC.pad hf

theorem weight_card (x : Fin n → Bool) :
    (∑ i, (x i).toNat) = #(univ.filter fun i => x i = true) := by
  rw [card_filter]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> rfl

theorem weight_neg (x : Fin n → Bool) :
    (∑ i, (!x i).toNat) = n - ∑ i, (x i).toNat := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i = true)
  simp at h
  rw [weight_card (fun i => !x i), weight_card x]
  simp
  omega

/-- Every input bit under AND lifting is a rectangle. -/
theorem lift_and {f : (Fin n → Bool) → Bool} (h : QC p W d f) :
    RC p W d (fun (x y : Fin n → Bool) => f (fun i => x i && y i)) := by
  induction h with
  | input d i => exact RC.rect d (fun x : Fin n → Bool => x i) (fun y : Fin n → Bool => y i)
  | const d b =>
    simpa using (RC.rect (p := p) (W := W) d
      (fun _ : Fin n → Bool => b) (fun _ : Fin n → Bool => true))
  | neg _ ih => exact RC.neg ih
  | conj h f _ ih =>
    exact RC.conj h (fun j (x y : Fin n → Bool) => f j (fun i => x i && y i)) ih
  | modp h hp f _ ih =>
    exact RC.modp h hp (fun j (x y : Fin n → Bool) => f j (fun i => x i && y i)) ih
  | pad _ ih => exact RC.pad ih

end QC

theorem qc_to_rc (F : ℕ → Bool) {n p W d : ℕ} (h : QC p W d (queryLift F n)) :
    RC p W d (Lift Bool.and F n) := h.lift_and

end PHCC
