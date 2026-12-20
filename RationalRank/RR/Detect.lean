import RR.Popular

/-!
# Detecting query blocks

Evaluate row products on the columns omitting a single bit. Minimal changes
are detected by one row. A second generation of changes requires two rows.
Excluding one more minimal change from a detected block costs one more row.
-/

noncomputable section

namespace RR

open Finset Module
variable {𝔽 : Type} [Field 𝔽] {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {K : ℕ}

/-- A vector in the row product space whose nonzero positions outside `Y`
are exactly the bits of `B` outside `Y`. -/
def Detect (w : Witness 𝔽 f K) (Y : Finset ι) (k : ℕ) (B : Finset ι) : Prop :=
  ∃ v ∈ rowSpace w k, ∀ j ∉ Y, v (univ.erase j) ≠ 0 ↔ j ∈ B

variable {w : Witness 𝔽 f K} {Y A B C : Finset ι} {k : ℕ}

/-- Erasing an unknown bit from a minimal change restores the base color
exactly when that bit belongs to the change. -/
private lemma erase_value (ha : Minimal f Y A) {j : ι} (hj : j ∉ Y) :
    f ((Y ∪ A) ∩ univ.erase j) = if j ∈ A then f Y else !(f Y) := by
  rw [Finset.inter_erase, Finset.inter_univ, Finset.erase_union_distrib, erase_eq_of_notMem hj]
  split
  · next h => exact ha.2 _ (erase_ssubset h)
  · next h =>
    rw [erase_eq_of_notMem h]
    exact Bool.eq_not_of_ne ha.1.2

private lemma row_hit (w : Witness 𝔽 f K) (ha : Minimal f Y A) {j : ι} (hj : j ∉ Y) :
    (w.M (f Y)).row (Y ∪ A) (univ.erase j) ≠ 0 ↔ j ∈ A := by
  rw [Matrix.row_apply, w.spec, erase_value ha hj]
  by_cases h : j ∈ A <;> simp [h]

private lemma row_miss (w : Witness 𝔽 f K) (ha : Minimal f Y A) {j : ι} (hj : j ∉ Y) :
    (w.M (!(f Y))).row (Y ∪ A) (univ.erase j) ≠ 0 ↔ j ∉ A := by
  rw [Matrix.row_apply, w.spec, erase_value ha hj]
  by_cases h : j ∈ A <;> simp [h]

theorem detect_skip (hd : Detect w Y k B) : Detect w Y (k+1) B := by
  obtain ⟨v, hv, hs⟩ := hd
  exact ⟨v, rowSpace_mono w (Nat.le_succ _) hv, hs⟩

private lemma rowSpace_row (w : Witness 𝔽 f K) (c : Bool) (X : Finset ι) :
    (w.M c).row X ∈ rowSpace w 1 := by
  simpa only [mul_one] using rowSpace_mul c X (rowSpace_one w)

theorem detect_init (w : Witness 𝔽 f K) (hc : Minimal f Y C) : Detect w Y 2 C :=
  detect_skip (k := 1) ⟨_, rowSpace_row w (f Y) (Y ∪ C), fun _ hj => row_hit w hc hj⟩

theorem detect_init' (w : Witness 𝔽 f K) (ha : Minimal f Y A) (hc : Minimal f (Y ∪ A) C) :
    Detect w Y 2 C := by
  refine ⟨_, rowSpace_mul (!(f Y)) (Y ∪ A)
    (rowSpace_row w (f (Y ∪ A)) ((Y ∪ A) ∪ C)), ?_⟩
  intro j hj
  rw [Pi.mul_apply, mul_ne_zero_iff, row_miss w ha hj]
  constructor
  · rintro ⟨hja, hnz⟩
    exact (row_hit w hc (by simp [hj, hja])).mp hnz
  · intro hjc
    have hja : j ∉ Y ∪ A := Finset.disjoint_right.mp hc.1.1 hjc
    exact ⟨fun h => hja (mem_union_right _ h), (row_hit w hc hja).mpr hjc⟩

theorem detect_step (hd : Detect w Y k B) (ha : Minimal f Y A) :
    Detect w Y (k+1) (B \ A) := by
  obtain ⟨v, hv, hs⟩ := hd
  refine ⟨_, rowSpace_mul (!(f Y)) (Y ∪ A) hv, ?_⟩
  intro j hj
  rw [Pi.mul_apply, mul_ne_zero_iff, row_miss w ha hj, hs j hj, mem_sdiff, and_comm]

/-- The part of the product space vanishing on the remaining bits. -/
private def vanishing (w : Witness 𝔽 f K) (k : ℕ) (Y : Finset ι) :
    Submodule 𝔽 (Finset ι → 𝔽) where
  carrier := {v | v ∈ rowSpace w k ∧ ∀ j ∉ Y, v (univ.erase j) = 0}
  add_mem' := by
    rintro v t ⟨hv, hv'⟩ ⟨ht, ht'⟩
    exact ⟨Submodule.add_mem _ hv ht, fun j hj => by rw [Pi.add_apply, hv' j hj, ht' j hj, add_zero]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  smul_mem' := by
    rintro r v ⟨hv, hv'⟩
    exact ⟨Submodule.smul_mem _ r hv, fun j hj => by rw [Pi.smul_apply, hv' j hj, smul_zero]⟩

private theorem vanishing_le (w : Witness 𝔽 f K) (k : ℕ) (Y : Finset ι) :
    vanishing w k Y ≤ rowSpace w k := fun _ h => h.1

/-- The codimension bounds the number of further successful queries on this path. -/
def yesCost (w : Witness 𝔽 f K) (k : ℕ) (Y : Finset ι) : ℕ :=
  finrank 𝔽 (rowSpace w k) - finrank 𝔽 (vanishing w k Y)

theorem yesCost_le (w : Witness 𝔽 f K) (k : ℕ) (Y : Finset ι) :
    yesCost w k Y ≤ 2^((K+2)*k) :=
  (Nat.sub_le _ _).trans (rowSpace_dim w k)

theorem yesCost_lt (hd : Detect w Y k B) (hn : B.Nonempty) (hdis : Disjoint Y B) :
    yesCost w k (Y ∪ B) < yesCost w k Y := by
  obtain ⟨v, hv, hs⟩ := hd
  have h : vanishing w k Y < vanishing w k (Y ∪ B) := by
    constructor
    · intro t ht
      exact ⟨ht.1, fun j hj => ht.2 j (fun hy => hj (mem_union_left _ hy))⟩
    · intro hle
      obtain ⟨i, hi⟩ := hn
      have hi' : i ∉ Y := Finset.disjoint_right.mp hdis hi
      have hv' : v ∈ vanishing w k (Y ∪ B) := by
        refine ⟨hv, ?_⟩
        intro j hj
        by_contra hnz
        have hy : j ∉ Y := fun hy => hj (mem_union_left _ hy)
        exact hj (mem_union_right _ ((hs j hy).mp hnz))
      exact (hs i hi').mpr hi ((hle hv').2 i hi')
  have hdlt := Submodule.finrank_lt_finrank_of_lt h
  have hdle := Submodule.finrank_mono (vanishing_le w k (Y ∪ B))
  unfold yesCost
  omega

/-- A popular block detected within the row product budget. -/
theorem popular_detect {β : ℕ} (w : Witness 𝔽 f K) (hb : 0 < β) (hl : Load f β)
    (Y : Finset ι) (D : Finset (Finset ι)) (A : Finset ι → Finset ι)
    (hD : D.Nonempty) (hA : ∀ x ∈ D, Minimal f Y (A x)) :
    ∃ B : Finset ι, B.Nonempty ∧ Disjoint Y B ∧ Detect w Y (4*β*(K+1)+2) B ∧
      D.card ≤ 4*β*(D.filter fun x => B ⊆ A x).card :=
  popular w hb hl Y D A hD hA (Detect w Y)
    (fun _ => detect_init w)
    (fun _ _ => detect_init' w)
    (fun _ _ => detect_skip)
    (fun _ _ hd _ => detect_step hd)

end RR
