import PCProof.Square
import Mathlib.Data.Nat.Sqrt

/-! # Sizes in the uniform square construction -/

namespace PCL.Uniform

abbrev Vtx (a : ℕ) := Fin (48*a)
abbrev Edge (a : ℕ) := Fin 1024 × Vtx a
abbrev Grid (a : ℕ) := Vtx a × Vtx a
abbrev Wire (a : ℕ) := Bool × Vtx a × Edge a

def blockSize (q : ℕ) := 2304 * (2050 + q^100352)
def threshold (q : ℕ) := (blockSize q + 2) * (blockSize q + 2) * blockSize q

lemma blockSize_pos (q : ℕ) : 0 < blockSize q := by
  unfold blockSize
  exact Nat.mul_pos (by decide) (Nat.add_pos_left (by decide) _)

lemma wire_count (a : ℕ) :
    Fintype.card (Wire a) = 4718592*(a*a) := by
  simp only [Wire, Edge, Vtx, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

lemma grid_count (a : ℕ) :
    Fintype.card (Grid a) = 2304*(a*a) := by
  simp only [Grid, Vtx, Fintype.card_prod, Fintype.card_fin]
  ring

lemma sizes {a C L : ℕ} (hc : 0 < C) (hca : C+2 ≤ a)
    (ha : a = Nat.sqrt (L / C)) :
    a*a*C ≤ L ∧ L / (C*4) ≤ a*a ∧ L + 2^(a*a) ≤ 2^(4718592*(a*a)) := by
  have hh : L / C ≤ a*a + a + a := by rw [ha]; exact Nat.sqrt_le_add _
  have hmul : a ≤ a*a := Nat.le_mul_of_pos_right _ (by omega)
  have hlarge : L / C ≤ 3*(a*a) := by omega
  have hl : L < (4*(a*a))*C := (Nat.div_lt_iff_lt_mul hc).1 (by omega)
  refine ⟨(Nat.le_div_iff_mul_le hc).mp (ha ▸ Nat.sqrt_le _), ?_, ?_⟩
  · rw [← Nat.div_div_eq_div_mul]
    omega
  · have h : a*a ≤ 2^(a*a) := Nat.lt_two_pow_self.le
    have hC : C ≤ 2^(a*a) := by omega
    have hL : L ≤ 2^(2+a*a+a*a) := by
      rw [pow_add,pow_add,show (2:ℕ)^2 = 4 by decide]
      exact hl.le.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) hC)
    have h2 : 2^(a*a) ≤ (2:ℕ)^(2+a*a+a*a) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ 2^(2+a*a+a*a) + 2^(2+a*a+a*a) := Nat.add_le_add hL h2
      _ = _ := (Nat.mul_two _).symm
      _ = 2^(2+a*a+a*a+1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end PCL.Uniform
