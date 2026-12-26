import PCProof.PCBudget
import Mathlib.Algebra.BigOperators.Field

/-!
# Coupling the masks in the crossed Index gadget

Each one-sided atom records its active rows and an address word padded by
dummy addresses. Restrict the product to complementary owner words, then
add a bit share. The share multiplicity cancels the conditioning factor.
The two marginal identities show that the symbols seen by either player
are uniform and independent of that player's mask and reads.
-/

namespace PCAll.Coupling
open Finset
open scoped Classical
noncomputable section

variable {X Y I Q : Type} [Fintype X] [Fintype Y] [Fintype I] [DecidableEq I]
  [Fintype Q] [DecidableEq Q]

abbrev Word (I : Type) := I → Bool
abbrev Address (I Q : Type) := I → Q

def flip (o : Word I) : Word I := fun i => !(o i)

def share (o : Word I) : Word I ≃ Word I where
  toFun t i := if o i then t i else !(t i)
  invFun t i := if o i then t i else !(t i)
  left_inv t := by funext i; cases h : o i <;> simp [h]
  right_inv t := by funext i; cases h : o i <;> simp [h]

/-- The joint distribution of the owner and padded address words is uniform.
Every other one-sided random variable is included in the atom x. -/
structure Side (X I Q : Type) [Fintype X] [Fintype I] [DecidableEq I] [Fintype Q]
    [DecidableEq Q] where
  p : X → ℝ
  active : X → Word I
  addr : X → Address I Q
  nonneg : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
  uniform : ∀ o a, (∑ x with active x = o ∧ addr x = a, p x) =
    1 / ((Fintype.card (Word I) : ℝ) * Fintype.card (Address I Q))

variable (L : Side X I Q) (R : Side Y I Q)

/-- A paired sample includes Alice's share as its last component. -/
abbrev Atom := {z : X × Y × Word I // R.active z.2.1 = flip (L.active z.1)}

def law (z : Atom L R) : ℝ := L.p z.val.1 * R.p z.val.2.1

theorem law_nonneg (z : Atom L R) : 0 ≤ law L R z :=
  mul_nonneg (L.nonneg _) (R.nonneg _)

def draw (z : Atom L R) : Draw I Q where
  shareA := z.val.2.2
  shareB := share (L.active z.val.1) z.val.2.2
  addressA := R.addr z.val.2.1
  addressB := L.addr z.val.1

theorem owner_left (z : Atom L R) : (draw L R z).owner = L.active z.val.1 := by
  funext i
  simp only [Draw.owner, draw, share, Equiv.coe_fn_mk]
  exact (show ∀ (a b : Bool), decide (b = if a then b else !b) = a by decide) _ _

theorem owner_right (z : Atom L R) : flip (draw L R z).owner = R.active z.val.2.1 := by
  rw [owner_left]
  exact z.property.symm

def av (F : X → Word I → Address I Q → ℝ) : ℝ :=
  (∑ t, ∑ a, ∑ x, L.p x * F x t a) /
    ((Fintype.card (Word I) : ℝ) * Fintype.card (Address I Q))

private theorem expand (F : X → Y → Word I → ℝ) :
    (∑ z : Atom L R, law L R z * F z.val.1 z.val.2.1 z.val.2.2) =
      ∑ x, ∑ y, ∑ t, if R.active y = flip (L.active x) then L.p x * R.p y * F x y t
        else 0 := by
  let P := fun z : X × Y × Word I => R.active z.2.1 = flip (L.active z.1)
  let G := fun z : X × Y × Word I => L.p z.1 * R.p z.2.1 * F z.1 z.2.1 z.2.2
  have e : (∑ z ∈ univ.filter P, G z) = ∑ z : Atom L R, G z.val :=
    sum_subtype _ (fun _ => by simp [P]) _
  rw [sum_filter] at e
  simp only [Fintype.sum_prod_type] at e
  exact e.symm

theorem left (F : X → Word I → Address I Q → ℝ) :
    (∑ z : Atom L R, law L R z * F z.val.1 (draw L R z).shareA (draw L R z).addressA) =
      av L F := by
  refine (expand L R (fun x y t => F x t (R.addr y))).trans ?_
  let d := (Fintype.card (Word I) : ℝ) * Fintype.card (Address I Q)
  have h (x : X) (t : Word I) :
      (∑ y, if R.active y = flip (L.active x) then L.p x * R.p y * F x t (R.addr y)
        else 0) =
      ∑ a, L.p x * F x t a / d := by
    rw [← sum_filter, ← sum_fiberwise _ R.addr]
    apply sum_congr rfl
    intro a _
    rw [filter_filter]
    calc
      _ = (∑ y with R.active y = flip (L.active x) ∧ R.addr y = a, R.p y)
            * (L.p x * F x t a) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro y hy
        rw [(mem_filter.mp hy).2.2]
        ring
      _ = _ := by rw [R.uniform]; unfold d; ring
  simp_rw [show ∀ x, (∑ y, ∑ t, if R.active y = flip (L.active x) then
      L.p x * R.p y * F x t (R.addr y) else 0) = ∑ t, ∑ a, L.p x * F x t a / d
      from fun x => sum_comm.trans (sum_congr rfl fun t _ => h x t)]
  rw [sum_comm]
  unfold av
  rw [sum_div]
  apply sum_congr rfl
  intro t _
  rw [sum_comm, sum_div]
  exact sum_congr rfl fun a _ => (sum_div _ _ _).symm

theorem right (F : Y → Word I → Address I Q → ℝ) :
    (∑ z : Atom L R, law L R z * F z.val.2.1 (draw L R z).shareB (draw L R z).addressB) =
      av R F := by
  refine (expand L R (fun x y t => F y (share (L.active x) t) (L.addr x))).trans ?_
  rw [← left R L]
  refine Eq.trans ?_ (expand R L (fun y x t => F y t (L.addr x))).symm
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  have h : R.active y = flip (L.active x) ↔ L.active x = flip (R.active y) := by
    constructor
    · intro e
      rw [e]
      funext i
      simp [flip]
    · intro e
      rw [e]
      funext i
      simp [flip]
  simp_rw [h, mul_comm (L.p x) (R.p y)]
  exact (share (L.active x)).sum_comp
    (fun t => if L.active x = flip (R.active y) then R.p y * L.p x * F y t (L.addr x)
      else 0)

variable [Nonempty Q]

theorem normalized : ∑ z : Atom L R, law L R z = 1 := by
  have e := left L R (fun _ _ _ => 1)
  simp only [mul_one, av, L.total, sum_const, card_univ, nsmul_eq_mul] at e
  rw [e]
  exact div_self (by positivity)

theorem av_le (F : X → Word I → Address I Q → ℝ) (ε : ℝ)
    (h : ∀ t a, ∑ x, L.p x * F x t a ≤ ε) : av L F ≤ ε := by
  unfold av
  rw [div_le_iff₀ (by positivity)]
  refine le_trans (b := ∑ _t : Word I, ∑ _a : Address I Q, ε)
    (sum_le_sum fun t _ => sum_le_sum fun a _ => h t a) ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Only the left (respectively right) symbols are used to specify a left
(respectively right) list. Filling the unused pair with the same symbols
is convenient because the two vertex sets are definitionally local. -/
def fixed (t : Word I) (a : Address I Q) : Draw I Q := ⟨t,t,a,a⟩

variable {s : ℕ} {A Z : Type} {rel : (I → Bool) → Z → Prop}
  (K : Type) [Field K] (P : Index A rel s) (E : Edges P) (e : Letter Q ≃ A)

/-- Construct the common law from separate guarantees, one for each player
at each fixed pair of local words. No assumption of independence of the
two players' successes is needed. -/
def perRequest
    (l : X → ∀ t a, Lists (restrictIndex P e (fixed t a)).A (16 * logSize s))
    (r : Y → ∀ t a, Lists (restrictIndex P e (fixed t a)).B (16 * logSize s))
    (hl : ∀ x t a i, L.active x i = true → (i,L.addr x i) ∈ (l x t a).mask)
    (hr : ∀ y t a i, R.active y i = true → (i,R.addr y i) ∈ (r y t a).mask)
    (hleft : ∀ t a j, (∑ x, if check K (8 * (16 * logSize s)) (l x t a)
      P.root E.first E.second (fun i => L.active x i = true) (L.addr x) j then (0:ℝ)
      else L.p x) ≤ error (logSize s))
    (hright : ∀ t a j, (∑ y, if check K (8 * (16 * logSize s)) (r y t a)
      P.root E.first E.second (fun i => R.active y i = true) (R.addr y) j then (0:ℝ)
      else R.p y) ≤ error (logSize s)) : PerRequest K P E e := by
  let S (z : Atom L R) : Sample P e (16 * logSize s) := {
    d := draw L R z
    left := l z.val.1 (draw L R z).shareA (draw L R z).addressA
    right := r z.val.2.1 (draw L R z).shareB (draw L R z).addressB
    usedLeft := by
      intro i hi
      rw [owner_left] at hi
      exact hl _ _ _ i hi
    usedRight := by
      intro i hi
      have h : R.active z.val.2.1 i = true := by
        rw [← owner_right L R z]
        simp [flip, hi]
      exact hr _ _ _ i h
  }
  refine { Ω := Atom L R
           weight := law L R
           nonneg := law_nonneg L R
           normalized := normalized L R
           sample := S
           estimate := ?_ }
  rintro ⟨b,j⟩
  cases b
  · let F (y : Y) (t : Word I) (a : Address I Q) : ℝ :=
      if check K (8 * (16 * logSize s)) (r y t a) P.root E.first E.second
        (fun i => R.active y i = true) (R.addr y) j then 0 else 1
    refine le_trans ?_ (av_le R F _ (fun t a => ?_))
    · rw [← right L R F]
      apply sum_le_sum
      intro z _
      have ho : (fun i => (draw L R z).owner i = false) =
          (fun i => R.active z.val.2.1 i = true) := by
        funext i
        rw [← owner_right L R z]
        simp [flip]
      simp only [Sample.good, Bool.false_eq_true, ↓reduceIte, S, F, ho, mul_ite, mul_zero, mul_one]
      exact le_rfl
    · simpa only [F, mul_ite, mul_zero, mul_one] using hright t a j
  · let F (x : X) (t : Word I) (a : Address I Q) : ℝ :=
      if check K (8 * (16 * logSize s)) (l x t a) P.root E.first E.second
        (fun i => L.active x i = true) (L.addr x) j then 0 else 1
    refine le_trans ?_ (av_le L F _ (fun t a => ?_))
    · rw [← left L R F]
      apply sum_le_sum
      intro z _
      simp only [Sample.good, ↓reduceIte, S, F, owner_left, mul_ite, mul_zero, mul_one]
      exact le_rfl
    · simpa only [F, mul_ite, mul_zero, mul_one] using hleft t a j

end
end PCAll.Coupling
