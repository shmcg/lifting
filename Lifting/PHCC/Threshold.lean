module

public import Lifting.PHCC.Geometry
public import Lifting.PHCC.Synthesis

@[expose] public section

/-!
# Exact nonadaptive threshold queries on intersection size

Both tails have short rectangle certificates. For the lower tail a certificate
identifies positions where both inputs are one. For the upper tail each selected
position carries a bit naming a party whose input is zero there.
-/

namespace PHCC
open Finset

def answers (u n : ℕ) (x y : Bits n) (i : Bool × Fin u) : Bool :=
  decide (i.2.val + 1 ≤ if i.1 then bitOverlap x y else n - bitOverlap x y)

namespace ThresholdNP

variable {u n : ℕ}

private abbrev Witness (u n : ℕ) := Fin u → Option (Fin n × Bool)

private def selected (w : Witness u n) : Finset (Fin n) :=
  univ.filter (fun j => ∃ i c, w i = some (j,c))

private def checkA (b x c : Bool) : Bool := if b then x else !x || c
private def checkB (b y c : Bool) : Bool := if b then y else !y || !c

private theorem local_complete : ∀ b x y : Bool, (x && y) = b →
    checkA b x x = true ∧ checkB b y x = true := by decide

private theorem local_sound : ∀ b x y c : Bool, checkA b x c = true →
    checkB b y c = true → (x && y) = b := by decide

private def A (i : Bool × Fin u) (w : Witness u n) (x : Bits n) : Bool :=
  decide (i.2.val + 1 ≤ (selected w).card ∧
    ∀ l j c, w l = some (j,c) → checkA i.1 (x j) c = true)

private def B (i : Bool × Fin u) (w : Witness u n) (y : Bits n) : Bool :=
  decide (∀ l j c, w l = some (j,c) → checkB i.1 (y j) c = true)

private theorem count (x y : Bits n) (b : Bool) :
    (if b then bitOverlap x y else n - bitOverlap x y) =
      #(univ.filter fun j => (x j && y j) = b) := by
  cases b with
  | true => exact Upper.weight_card Bool.and x y
  | false =>
    change n - gadgetWeight Bool.and x y = _
    rw [← Upper.weight_neg, Upper.weight_card]
    apply congrArg Finset.card
    ext j
    simp only [mem_filter]
    cases x j <;> cases y j <;> simp

private theorem complete (x y : Bits n) (i : Bool × Fin u)
    (h : i.2.val + 1 ≤ #(univ.filter fun j => (x j && y j) = i.1)) :
    ∃ w, A i w x = true ∧ B i w y = true := by
  obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin u) by
      rw [Fintype.card_coe, Fintype.card_fin, hcard]; omega)
  let tag := fun j : ↥S => some (j.val, x j.val)
  let w : Witness u n := Function.extend e tag (fun _ => none)
  have hsel : S ⊆ selected w := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, e ⟨j,hj⟩, x j,
      e.injective.extend_apply tag (fun _ => none) ⟨j,hj⟩⟩
  have checks (l : Fin u) (j : Fin n) (c : Bool) (hl : w l = some (j,c)) :
      checkA i.1 (x j) c = true ∧ checkB i.1 (y j) c = true := by
    by_cases hmem : ∃ k, e k = l
    · obtain ⟨k,rfl⟩ := hmem
      unfold w at hl
      rw [e.injective.extend_apply] at hl
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hl)
      exact local_complete _ _ _ (mem_filter.mp (hsub k.property)).2
    · unfold w at hl
      rw [Function.extend_apply' _ _ _ hmem] at hl
      cases hl
  exact ⟨w, decide_eq_true ⟨hcard.ge.trans (card_le_card hsel),
    fun l j c hl => (checks l j c hl).1⟩, decide_eq_true
      (fun l j c hl => (checks l j c hl).2)⟩

private theorem sound (x y : Bits n) (i : Bool × Fin u)
    (w : Witness u n) (ha : A i w x = true) (hb : B i w y = true) :
    i.2.val + 1 ≤ #(univ.filter fun j => (x j && y j) = i.1) := by
  simp only [A, B, decide_eq_true_eq] at ha hb
  refine ha.1.trans (card_le_card ?_)
  intro j hj
  obtain ⟨_, l, c, hl⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_univ _, local_sound _ _ _ c (ha.2 l j c hl) (hb l j c hl)⟩

end ThresholdNP

open ThresholdNP in
/-- A single witness alphabet suffices for all 2u nonadaptive queries.
Unused slots are empty, and duplicates count only once. -/
theorem threshold_queries (n u : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (A B : Bool × Fin u → W → Bits n → Bool),
      Fintype.card W ≤ (2*n+2)^u ∧ ∀ x y i, answers u n x y i = true ↔
        ∃ w, A i w x = true ∧ B i w y = true := by
  refine ⟨Witness u n, inferInstance, A, B, ?_, ?_⟩
  · simp only [Witness, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_le_pow_left (by omega) u
  · intro x y i
    simp only [answers, decide_eq_true_eq, count]
    exact ⟨complete x y i, fun ⟨w,ha,hb⟩ => sound x y i w ha hb⟩

end PHCC

/-!
# Decoding the answers to the two families of threshold queries

If two inputs agree on all answers, their intersection sizes are equal
or both sizes lie in the constant central interval. Thus the decoder may
accept exactly the answer vectors attained by accepting inputs.
-/

namespace PHCC

private theorem threshold_agreement {w z u : ℕ}
    (h : ∀ i : Fin u, (i.val + 1 ≤ w ↔ i.val + 1 ≤ z)) :
    w = z ∨ (u ≤ w ∧ u ≤ z) := by
  by_cases hm : min w z < u
  · have ht := h ⟨min w z, hm⟩
    simp only at ht
    omega
  omega

private theorem answers_sound {n u : ℕ} (F : ℕ → Bool) (hc : Central F n u 1)
    {x y x' y' : Bits n} (h : answers u n x y = answers u n x' y') :
    Lift Bool.and F n x y = Lift Bool.and F n x' y' := by
  have lo := threshold_agreement (u := u) (w := bitOverlap x y) (z := bitOverlap x' y')
    (fun i => by simpa only [answers, ite_true, decide_eq_decide] using congrFun h (true, i))
  have hi := threshold_agreement (u := u) (w := n - bitOverlap x y) (z := n - bitOverlap x' y')
    (fun i => by simpa [answers] using congrFun h (false, i))
  have middle : ∀ j, u ≤ j → j + u ≤ n → F j = F u := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rfl
    | succ j hj ih =>
      intro hj'
      exact (hc j hj hj').symm.trans (ih (by omega))
  change F (bitOverlap x y) = F (bitOverlap x' y')
  have hxy := overlap_le x y
  have hxy' := overlap_le x' y'
  by_cases he : bitOverlap x y = bitOverlap x' y'
  · rw [he]
  exact (middle _ (by omega) (by omega)).trans (middle _ (by omega) (by omega)).symm

/-- A single nonadaptive decoder works for every input at this length. -/
theorem threshold_decoder {n u : ℕ} (F : ℕ → Bool) (hc : Central F n u 1) :
    ∃ D : ((Bool × Fin u) → Bool) → Bool,
      ∀ x y : Bits n, D (answers u n x y) = Lift Bool.and F n x y := by
  classical
  refine ⟨fun a => decide (∃ x y : Bits n, answers u n x y = a ∧
    Lift Bool.and F n x y = true), ?_⟩
  intro x y
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨x', y', ha, hF⟩
    exact (answers_sound F hc ha).symm.trans hF
  · exact fun h => ⟨x, y, rfl, h⟩

end PHCC
