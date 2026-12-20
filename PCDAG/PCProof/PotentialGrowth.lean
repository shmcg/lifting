import PCProof.PotentialWalsh
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Positivity

/-! A degree expansion argument for the Walsh frequencies of two binary strings.
The larger string is added, shifted up by either one or two, to the smaller one.
Away from the two top bits the two resulting images are disjoint injections.
-/
namespace PCL.Walsh
open Finset

variable {n : ℕ}

def height (x : W n) : ℕ :=
  (univ.filter fun i => x i ≠ 0).sup fun i => i.val + 1

lemma height_le (x : W n) (a : ℕ) : height x ≤ a ↔ ∀ i, x i ≠ 0 → i.val + 1 ≤ a := by
  simp [height, Finset.sup_le_iff]

lemma under {x : W n} {i : Fin n} (hi : x i ≠ 0) : i.val+1 ≤ height x :=
  (height_le x _).mp le_rfl i hi

lemma height_zero {x : W n} (hx : height x = 0) : x = 0 := by
  funext i
  by_contra hi
  have hh := under (x := x) (i := i) hi
  omega

lemma height_hit {x : W n} (hx : 0 < height x) : ∃ i, x i ≠ 0 ∧ i.val + 1 = height x := by
  by_contra! h
  have hh : height x ≤ height x - 1 := by
    rw [height_le]
    intro i hi
    have := h i hi
    have hle := under hi
    omega
  omega

lemma gap_pos (c : Bool) : 0 < gap c ∧ gap c ≤ 2 := by cases c <;> decide

lemma height_add_shift (x y : W n) (c : Bool) (h : height y ≤ height x)
    (hx : 0 < height x) (ht : height x + 2 ≤ n) :
    height (y + shift c x) = height x + gap c := by
  obtain ⟨hc,hc'⟩ := gap_pos c
  apply Nat.le_antisymm
  · rw [height_le]
    intro i hi
    by_cases hy : y i = 0
    · simp only [Pi.add_apply,hy,zero_add,shift] at hi
      split at hi
      · rename_i hci
        have hh := under hi
        dsimp at hh
        omega
      · contradiction
    · have := under hy
      omega
  · obtain ⟨i,hi,hval⟩ := height_hit hx
    let j : Fin n := ⟨i.val + gap c, by omega⟩
    have hj : y j = 0 := by
      by_contra hj
      have hh := under hj
      dsimp [j] at hh
      omega
    have hsd : shift c x j = x i := by
      unfold shift
      rw [if_pos (show gap c ≤ j.val by dsimp [j]; omega)]
      exact congrArg x (Fin.ext (by dsimp [j]; omega))
    have hne : (y + shift c x) j ≠ 0 := by simpa [hj,hsd]
    have := under hne
    dsimp [j] at this
    omega

def small (w : V n) : Prop :=
  w ≠ 0 ∧ height w.1 + 2 ≤ n ∧ height w.2 + 2 ≤ n
instance (w : V n) : Decidable (small w) := by unfold small; infer_instance

def side (w : V n) : Bool := decide (height w.2 ≤ height w.1)
def grow (w : V n) (c : Bool) := shear (side w) c w

lemma grow_rel (w : V n) (hw : small w) (c : Bool) :
    let z := grow w c
    if side w then height z.1 + gap c = height z.2 else height z.2 + gap c = height z.1 := by
  obtain ⟨hw,h1,h2⟩ := hw
  have hp : 0 < height w.1 ∨ 0 < height w.2 := by
    by_contra! h
    exact hw (Prod.ext (height_zero (Nat.eq_zero_of_le_zero h.1))
      (height_zero (Nat.eq_zero_of_le_zero h.2)))
  by_cases he : height w.2 ≤ height w.1
  · simpa [grow,shear,side,he] using (height_add_shift w.1 w.2 c he (by omega) h1).symm
  · simpa [grow,shear,side,he] using (height_add_shift w.2 w.1 c (by omega) (by omega) h2).symm

lemma grow_nz (w : V n) (hw : small w) (c : Bool) : grow w c ≠ 0 := by
  have h := grow_rel w hw c
  have := gap_pos c
  intro he
  rw [he] at h
  have hz : height (0 : W n) = 0 := by simp [height]
  simp only [Prod.fst_zero,Prod.snd_zero,hz] at h
  split at h <;> omega

lemma grow_inj (w v : V n) (hw : small w) (hv : small v) (c d : Bool)
    (h : grow w c = grow v d) : w = v ∧ c = d := by
  have h1 := grow_rel w hw c
  have h2 := grow_rel v hv d
  rw [h] at h1
  have hh : side w = side v ∧ gap c = gap d := by
    have := gap_pos c
    have := gap_pos d
    dsimp only at h1 h2
    split at h1 <;> split at h2 <;> simp_all only [Bool.not_eq_true, true_and] <;> omega
  have hd : c = d := by
    have hcd := hh.2
    cases c <;> cases d <;> simp_all [gap]
  refine ⟨?_, hd⟩
  unfold grow at h
  rw [hh.1, hd] at h
  have := congrArg (shear (side v) d) h
  simpa only [shear_invol] using this

end PCL.Walsh
