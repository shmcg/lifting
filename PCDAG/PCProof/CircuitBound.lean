import PCProof.Circuit
import PCProof.CircuitExpander
import PCProof.Tseitin

/-!
# A monotone function at every large input length

The constant gadget need only lift Tseitin search on the incidence systems
of CircuitExpander. The same address type Q works at every length. We use
the explicit integer denominator 24·|Q|^450 in the exponential bound.
-/
namespace PCL.SpanGame
open Finset

variable {I V Q : Type} [Fintype I] [Fintype V] [Fintype Q]
  [DecidableEq I] [DecidableEq Q]

/-- Ignore any unallocated ports. -/
def padded {L : ℕ} (star : V → Finset I) (charge : V → ZMod 2)
    (ports : Port star Q ↪ Fin L) (z : Fin L → Prop) : Prop :=
  accepts star charge (fun p => z (ports p))

omit [Fintype I] [Fintype V] [Fintype Q] in
lemma padded_monotone {L : ℕ} (star : V → Finset I) (charge : V → ZMod 2)
    (ports : Port star Q ↪ Fin L) :
    Monotone (padded star charge ports) := by
  intro z z' hz
  exact monotone (Q := Q) star charge
    (a := fun p => z (ports p)) (b := fun p => z' (ports p)) (fun p => hz _)

/-- Padding costs one input gate per available bit, and no internal gates. -/
noncomputable def asPaddedDag {L : ℕ} [Nonempty V] [Nonempty Q]
    (star : V → Finset I) (charge : V → ZMod 2)
    (even : ∀ i, (∑ v, if i ∈ star v then (1 : ZMod 2) else 0) = 0)
    (odd : ∑ v, charge v = 1)
    (ports : Port star Q ↪ Fin L) {s : ℕ}
    (C : MonoCircuit (Fin L) s) (hc : C.Computes (padded star charge ports)) :
    RectDAG (I → Q) (I → Q → Bool) V
      (fun x y => Tseitin star charge (fun i => y i (x i))) (L + s) := by
  classical
  letI : Nonempty (Port star Q) :=
    ⟨⟨Classical.arbitrary V,fun _ => Classical.arbitrary Q⟩⟩
  let readPort : Fin L → Port star Q := Function.invFun ports
  have left (p : Port star Q) : readPort (ports p) = p :=
    Function.leftInverse_invFun ports.injective p
  let Y := fun (x : I → Q) (i : Fin L) => yes star x (readPort i)
  let N := fun (y : I → Q → Bool) (i : Fin L) => no star charge y (readPort i)
  have hy (x : I → Q) : padded star charge ports (Y x) := by
    unfold padded
    simpa only [Y,left] using positive star charge even odd x
  have hn (y : I → Q → Bool) : ¬padded star charge ports (N y) := by
    unfold padded
    simpa only [N,left] using negative star charge y
  have D := C.rectangles hc Y N hy hn
      (fun x y => Tseitin star charge (fun i => y i (x i)))
      (fun i => (readPort i).1) (fun i => conflict star charge (readPort i))
  simpa only [Fintype.card_fin] using D

abbrev Vert (a : ℕ) := Fin (24*a)
abbrev Edge (a : ℕ) := Expander.Arc (Vert a)

lemma edges (a : ℕ) : Fintype.card (Edge a) = 432*a := by
  simp only [Edge, Vert, Expander.Arc, Fintype.card_prod, Fintype.card_fin]
  omega

/-- The single quantitative case needed from lifting. -/
def LiftCase (Q : Type) (a₀ : ℕ) : Prop :=
  ∀ a ≥ a₀, ∀ (star : Vert a → Finset (Edge a)) (charge : Vert a → ZMod 2)
    (s : ℕ), s ≤ 2 ^ Fintype.card (Edge a) →
      RectDAG (Edge a → Q) (Edge a → Q → Bool) (Vert a)
        (fun x y => Tseitin star charge (fun i => y i (x i))) s →
          Refutes ℚ (Tseitin star charge) a

def denom (Q : Type) [Fintype Q] := 24 * Fintype.card Q ^ 450

omit [DecidableEq Q] in
lemma denom_pos (Q : Type) [Fintype Q] [Nonempty Q] : 0 < denom Q :=
  Nat.mul_pos (by decide) (pow_pos Fintype.card_pos _)

lemma overhead {a C L : ℕ} (ha : C ≤ a) (hC : 0 < C) (hL : L / C = a) :
    L + 2^a ≤ 2^(432*a) := by
  have h₁ : L < (a+1)*C := (Nat.div_lt_iff_lt_mul hC).mp (by omega)
  have h₂ : a+1 ≤ 2^a := Nat.lt_two_pow_self
  have h₃ : L ≤ 2^(a+a) := by
    rw [pow_add]
    exact h₁.le.trans (Nat.mul_le_mul h₂ (by omega))
  calc
    _ ≤ 2^(a+a) + 2^(a+a) :=
      Nat.add_le_add h₃ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2^(a+a+1) := by rw [pow_succ, Nat.mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- All lengths beyond the threshold admit a specific sparse binary span
predicate. Its internal gate lower bound is measured in the padded length. -/
theorem hard_span [Nonempty Q] {a₀ : ℕ} (lift : LiftCase Q a₀) (L : ℕ)
    (hL : (a₀ + denom Q) * denom Q ≤ L) :
    let a := L / denom Q
    ∃ (star : Vert a → Finset (Edge a)) (charge : Vert a → ZMod 2)
        (ports : Port star Q ↪ Fin L),
      (∀ v, (star v).card ≤ 450) ∧ Monotone (padded star charge ports) ∧
      ∀ (s : ℕ) (C : MonoCircuit (Fin L) s),
        C.Computes (padded star charge ports) → 2^a < s := by
  let a := L / denom Q
  have hd := denom_pos Q
  have ha₀ : a₀ + denom Q ≤ a := (Nat.le_div_iff_mul_le hd).mpr hL
  have ha : 0 < a := by omega
  have hv : 4 ≤ Fintype.card (Vert a) := by rw [Fintype.card_fin]; omega
  letI : Nonempty (Vert a) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨star,even,small,gap⟩ := Expander.exists_star a ha
  obtain ⟨charge,odd,hard⟩ := choose_charge star hv gap
  have hsize : Fintype.card (Port star Q) ≤ Fintype.card (Fin L) := by
    calc
      _ ≤ Fintype.card (Vert a) * Fintype.card Q^450 := length_bound star small
      _ = a * denom Q := by rw [Fintype.card_fin,denom]; ring
      _ ≤ L := Nat.div_mul_le_self L _
      _ = _ := (Fintype.card_fin _).symm
  obtain ⟨ports⟩ := Function.Embedding.nonempty_of_card_le hsize
  refine ⟨star,charge,ports,small,padded_monotone star charge ports,?_⟩
  intro s C computes
  by_contra! h
  have hs : L + s ≤ 2 ^ Fintype.card (Edge a) := by
    rw [edges]
    exact (Nat.add_le_add_left h L).trans (overhead (a := a) (by omega) hd rfl)
  exact hard (lift a (by omega) star charge _ hs
    (asPaddedDag star charge even odd ports C computes))

/-- Exponential lower bound for fan-in-two monotone Boolean circuits,
given the precise lifting instance used above. -/
theorem exponential [Nonempty Q] {a₀ : ℕ} (lift : LiftCase Q a₀) :
    ∃ c L₀ : ℕ, 0 < c ∧ ∀ L ≥ L₀,
      ∃ f : (Fin L → Prop) → Prop, Monotone f ∧
        ∀ (s : ℕ) (C : MonoCircuit (Fin L) s), C.Computes f → 2^(L/c) < s := by
  refine ⟨denom Q, (a₀ + denom Q) * denom Q, denom_pos Q, ?_⟩
  intro L hL
  obtain ⟨star,c,ports,_,mono,hard⟩ := hard_span lift L hL
  exact ⟨padded star c ports,mono,hard⟩

end PCL.SpanGame
