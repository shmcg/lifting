/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.Hierarchy.Blocks

/-! # Splitting a long inner product into independent prescribed answers -/

public section

namespace Cslib.Communication.Hierarchy

variable {m s r k : ℕ}

private def piece (x : Side (s*m)) (i : Fin s) : Side m :=
  (fun j => x.1 (finProdFinEquiv (i,j)), if i.val = 0 then x.2 else false)

/-- Put the two masks on the first block. -/
private theorem value_sum (hs : 1 ≤ s) (x y : Side (s*m)) :
    ∑ i : Fin s, value (piece x i) (piece y i) = value x y := by
  let z : Fin s := ⟨0, hs⟩
  have mask (v : Bool) : (∑ i : Fin s, if i.val = 0 then v else false) = v := by
    change (∑ i : Fin s, if i.val = z.val then v else (0 : Bool)) = v
    simp only [Fin.val_inj, Fintype.sum_ite_eq']
  have h := Fintype.sum_equiv (finProdFinEquiv (m := s) (n := m))
    (fun ij => x.1 (finProdFinEquiv ij) * y.1 (finProdFinEquiv ij))
    (fun i => x.1 i * y.1 i) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  simp only [value, piece, Finset.sum_add_distrib, mask, h]

private def prescribe {m : ℕ} (v : Side m) (b : Bool) : Side m := (v.1, v.2 + (!b))

private theorem prescribe_iff (v w : Side m) (b : Bool) :
    masked m (prescribe v b) w ↔ value v w = b := by
  unfold masked prescribe value
  dsimp only
  cases (∑ i, v.1 i * w.1 i) <;> cases v.2 <;> cases w.2 <;> cases b <;> decide

private def fill {α : Type} (f : Fin s → α) (a : α) (i : Fin r) : α :=
  if hi : i.val < s then f ⟨i.val, hi⟩ else a

private theorem prescribed_blocks (hsr : s ≤ r) (z : Word s) (x y : Side (s*m)) :
    blocks m r
      (fill (fun i => prescribe (piece x i) (z i)) (0, true))
      (fill (piece y) (0, false)) ↔
    ∀ i : Fin s, value (piece x i) (piece y i) = z i := by
  constructor
  · intro h i
    have h' := h (i.castLE hsr)
    simpa only [fill, Fin.val_castLE, dite_eq_left i.isLt, prescribe_iff] using h'
  · intro h i
    by_cases hi : i.val < s
    · simpa only [fill, dite_eq_left hi, prescribe_iff] using h ⟨i.val, hi⟩
    · simp [fill, hi, masked, value]; rfl

/-- Guess the word of block answers, using only the odd-parity guesses. Testing
any particular guess is a local substitution into the same AND of masked blocks.
Merging the guess into a top OR costs just `s` extra bits. -/
theorem split_inner_product (hk : 1 ≤ k) (hs : 1 ≤ s) (hsr : s ≤ r) {t : ℕ}
    (h : S k t (blocks m r)) : S k (s + t) (masked (s*m)) := by
  let I := {z : Word s // (∑ i, z i) = true}
  let g : I → Side (s*m) → Side (s*m) → Prop :=
    fun z x y => ∀ i : Fin s, value (piece x i) (piece y i) = z.val i
  have hI : Fintype.card I ≤ 2^s := by
    apply (Fintype.card_subtype_le _).trans
    simp [Word]
  have odd (x y : Side (s*m)) : masked (s*m) x y ↔ ∃ z, g z x y := by
    rw [masked, ← value_sum hs]
    constructor
    · intro hx
      exact ⟨⟨_, hx⟩, fun _ => rfl⟩
    · rintro ⟨z, hz⟩
      exact (Finset.sum_congr rfl (fun i _ => hz i)).trans z.property
  have : Nonempty I := by
    have hv : masked (s*m) (0, true) (0, false) := by simp [masked, value]; rfl
    obtain ⟨z, _⟩ := (odd _ _).mp hv
    exact ⟨z⟩
  have hg (z : I) : S k t (g z) := by
    refine (h.pull (fun x => fill (fun i => prescribe (piece x i) (z.val i)) (0, true))
      (fun y => fill (piece y) (0, false))).congr ?_
    exact prescribed_blocks hsr z.val
  exact (S.merge hk hI hg).congr (fun x y => (odd x y).symm)

/-- A cheap Σₖ protocol for the block tests would speed up inner product recursively. -/
theorem ipCost_step (hk : 1 ≤ k) (m : ℕ) (s : ℕ) (hs : 1 ≤ s)
    (hsr : s ≤ (ipCost k m + 1)^2) :
    ipCost k (s*m) ≤ s + blockCost k m :=
  (split_inner_product hk hs hsr (cost_spec hk (blocks m (copies k m)))).cost_le

end Cslib.Communication.Hierarchy
