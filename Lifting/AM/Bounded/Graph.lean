/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Family

/-!
# From double-size orientations to candidate losses

For disjoint candidates, evaluate the orientation of their union. For
overlapping candidates the value is immaterial, since a proposal covering
a label active on the opposite side already witnesses acceptance.
-/

@[expose] public noncomputable section
namespace UAM.Bounded

variable {n c k r : ℕ}

/-- The edge score for a proposed set and a candidate. -/
def edge (χ : Cand c (r+r) → W n → ℝ) (J : Cand c r) (E : W n) (S : Cand c r) : ℝ :=
  if h : Disjoint J.val S.val then
    χ ⟨J.val ∪ S.val, by rw [Finset.card_union_of_disjoint h, J.property, S.property]⟩ E
  else 1/2

def aLoss (χ : Cand c (r+r) → W n → ℝ) (i : Option (Cand c r))
    (E : W n) (S : Cand c r) : ℝ :=
  match i with
  | none => 0
  | some J => 1 - edge χ J E S

def bLoss (χ : Cand c (r+r) → W n → ℝ) (i : Option (Cand c r))
    (E : W n) (S : Cand c r) : ℝ :=
  match i with
  | none => 0
  | some J => edge χ J E S

def touches (i : Option (Cand c r)) (J : Cand c r) : Prop :=
  ∃ S, i = some S ∧ ¬ Disjoint S.val J.val

def live (a : Lab c → Bool) (i : Option (Cand c r)) : Prop :=
  ∀ S, i = some S → active a S

def test (a : Lab c → Bool) (i : Option (Cand c r)) : Prop :=
  ∃ S, i = some S ∧ ∃ l ∈ S.val, a l = true

variable {C : Family n c k} {τ : ℝ} {D x y : W n}
  {χ : Cand c (r+r) → W n → ℝ}

lemma edge_bound (hχ : ∀ S E, 0 ≤ χ S E ∧ χ S E ≤ 1)
    (J : Cand c r) (E : W n) (S : Cand c r) :
    0 ≤ edge χ J E S ∧ edge χ J E S ≤ 1 := by
  unfold edge
  split
  · exact hχ _ _
  · norm_num

lemma aLoss_bound (hχ : ∀ S E, 0 ≤ χ S E ∧ χ S E ≤ 1)
    (i : Option (Cand c r)) (E : W n) (S : Cand c r) :
    0 ≤ aLoss χ i E S ∧ aLoss χ i E S ≤ 1 := by
  cases i with
  | none => simp [aLoss]
  | some J =>
    have he := edge_bound hχ J E S
    exact ⟨sub_nonneg.mpr he.2, sub_le_self _ he.1⟩

lemma bLoss_bound (hχ : ∀ S E, 0 ≤ χ S E ∧ χ S E ≤ 1)
    (i : Option (Cand c r)) (E : W n) (S : Cand c r) :
    0 ≤ bLoss χ i E S ∧ bLoss χ i E S ≤ 1 := by
  cases i with
  | none => simp [bLoss]
  | some J => exact edge_bound hχ J E S

private lemma union_active {a : Lab c → Bool} {J S : Cand c r}
    (hj : active a J) (hs : active a S) (hd : Disjoint S.val J.val) :
    active a (r := r+r)
      ⟨S.val ∪ J.val, by rw [Finset.card_union_of_disjoint hd, S.property, J.property]⟩ := by
  intro i hi
  exact (Finset.mem_union.mp hi).elim (hs i) (hj i)

lemma aLoss_small (hg : Accurate C τ χ D x y)
    {i : Option (Cand c r)} (hi : live (C.A x) i)
    {J : Cand c r} (hj : active (C.A x) J) (hn : ¬touches i J) :
    smooth τ D (fun E => aLoss χ i E J) ≤ 0.01 := by
  cases i with
  | none => norm_num [aLoss, smooth_const]
  | some S =>
    have hd : Disjoint S.val J.val := by
      by_contra h
      exact hn ⟨S, rfl, h⟩
    have h := hg.1 _ (union_active hj (hi S rfl) hd)
    simp only [aLoss, edge, dite_eq_left hd, smooth_sub, smooth_const]
    linarith only [h]

lemma bLoss_small (hg : Accurate C τ χ D x y)
    {i : Option (Cand c r)} (hi : live (C.B y) i)
    {J : Cand c r} (hj : active (C.B y) J) (hn : ¬touches i J) :
    smooth τ D (fun E => bLoss χ i E J) ≤ 0.01 := by
  cases i with
  | none => norm_num [bLoss, smooth_const]
  | some S =>
    have hd : Disjoint S.val J.val := by
      by_contra h
      exact hn ⟨S, rfl, h⟩
    simp only [bLoss, edge, dite_eq_left hd]
    exact hg.2 _ (union_active hj (hi S rfl) hd)

/-- If the active candidate meets a proposal, the local test succeeds. -/
lemma test_touch {a : Lab c → Bool} {i : Option (Cand c r)} {J : Cand c r}
    (ha : active a J) (ht : touches i J) : test a i := by
  obtain ⟨S, hi, hd⟩ := ht
  obtain ⟨l, hS, hJ⟩ := Finset.not_disjoint_iff.mp hd
  exact ⟨S, hi, l, hS, ha l hJ⟩

lemma found_left (x y : W n) (i : Option (Cand c r))
    (ha : live (C.A x) i) (hb : test (C.B y) i) : Found C x y := by
  obtain ⟨S, hi, l, hl, h⟩ := hb
  exact ⟨l, ha S hi l hl, h⟩

lemma found_right (x y : W n) (i : Option (Cand c r))
    (ha : test (C.A x) i) (hb : live (C.B y) i) : Found C x y := by
  obtain ⟨S, hi, l, hl, h⟩ := ha
  exact ⟨l, h, hb S hi l hl⟩

end UAM.Bounded
