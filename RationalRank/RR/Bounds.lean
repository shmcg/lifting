import CslibFrontier.Foundations.Data.Nat.Clog
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Explicit arithmetic for the depth bound

The logarithmic rank parameter is `K`. First keep the packing and load bounds
symbolic, then substitute their respective degree-four and degree-eight estimates.
-/

namespace RR

def packMax (K : ℕ) := 8 * (4 * K + 8)^4 + 4
def loadMax (b : ℕ) := 64 * (b + 1)^2
def phaseLog (K b : ℕ) := (b + 1) * ((K + 2) * (b + 1) + 1)
def queryFactors (K β : ℕ) := 4 * β * (K + 1) + 2
def noBudget (K b β : ℕ) := 2 * (4 * β * (phaseLog K b + 1))
def yesBudget (K β : ℕ) := 2 ^ ((K + 2) * queryFactors K β)
def depthBound (K b β : ℕ) := (noBudget K b β + 1) * (Nat.clog 2 (yesBudget K β + 1) + 1)

private theorem phaseLog_le (K b : ℕ) :
    phaseLog K b + 1 ≤ 4 * (K + 1) * (b + 1)^2 := by
  have h : (K + 2) * (b + 1) ≤ 2 * (K + 1) * (b + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hp : 0 < (K + 1) * (b + 1) := by positivity
  rw [Nat.mul_assoc] at h
  have h' : (K + 2) * (b + 1) + 1 ≤ 3 * ((K + 1) * (b + 1)) := by omega
  have hp' : 0 < (K + 1) * (b + 1)^2 := by positivity
  calc
    phaseLog K b + 1 ≤ (b + 1) * (3 * ((K + 1) * (b + 1))) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ h') _
    _ = 3 * ((K + 1) * (b + 1)^2) + 1 := by ring
    _ ≤ 4 * ((K + 1) * (b + 1)^2) := by omega
    _ = _ := by rw [Nat.mul_assoc]

private theorem noBudget_le (K b : ℕ) {β : ℕ} (hβ : 0 < β) :
    noBudget K b β + 1 ≤ 33 * β * (K + 1) * (b + 1)^2 := by
  have hp : 0 < β * (K + 1) * (b + 1)^2 := by positivity
  calc
    noBudget K b β + 1 ≤ 2 * (4 * β * (4 * (K + 1) * (b + 1)^2)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (phaseLog_le K b))) _
    _ = 32 * (β * (K + 1) * (b + 1)^2) + 1 := by ring
    _ ≤ 33 * (β * (K + 1) * (b + 1)^2) := by omega
    _ = _ := by ring

private theorem searchCost_le (K : ℕ) {β : ℕ} (hβ : 0 < β) :
    Nat.clog 2 (yesBudget K β + 1) + 1 ≤ 14 * β * (K + 1)^2 := by
  have hq : queryFactors K β ≤ 6 * (β * (K + 1)) := by
    have hp : 0 < β * (K + 1) := by positivity
    rw [queryFactors, Nat.mul_assoc]
    omega
  have hp : 0 < β * (K + 1)^2 := by positivity
  have hlog := Nat.clog_succ_le 2 (yesBudget K β)
  rw [yesBudget, Nat.clog_pow _ _ (by decide)] at hlog
  calc
    Nat.clog 2 (yesBudget K β + 1) + 1 ≤ (K + 2) * queryFactors K β + 2 :=
      Nat.succ_le_succ hlog
    _ ≤ 2 * (K + 1) * (6 * (β * (K + 1))) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by omega) hq) _
    _ = 12 * (β * (K + 1)^2) + 2 := by ring
    _ ≤ 14 * (β * (K + 1)^2) := by omega
    _ = _ := by ring

/-- Dimension-free depth bound with the packing and load parameters left explicit. -/
theorem depthBound_le_poly (K b : ℕ) {β : ℕ} (hβ : 0 < β) :
    depthBound K b β ≤ 2^9 * β^2 * (b + 1)^2 * (K + 1)^3 := by
  calc
    depthBound K b β ≤ (33 * β * (K + 1) * (b + 1)^2) * (14 * β * (K + 1)^2) :=
      Nat.mul_le_mul (noBudget_le K b hβ) (searchCost_le K hβ)
    _ = 462 * β^2 * (b + 1)^2 * (K + 1)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

private theorem packMax_le (K : ℕ) : packMax K + 1 ≤ 2^16 * (K + 1)^4 := by
  have hp : 0 < (K + 1)^4 := by positivity
  calc
    packMax K + 1 ≤ 8 * (8 * (K + 1))^4 + 4 + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _) _
    _ = 32768 * (K + 1)^4 + 5 := by ring
    _ ≤ _ := by norm_num; omega

/-- The degree-27 estimate with an absolute numerical constant. -/
theorem depthBound_le (K : ℕ) :
    depthBound K (packMax K) (loadMax (packMax K)) ≤ 2^117 * (K + 1)^27 := by
  calc
    _ ≤ 2^9 * loadMax (packMax K)^2 * (packMax K + 1)^2 * (K + 1)^3 :=
      depthBound_le_poly K _ (by unfold loadMax; positivity)
    _ = 2^21 * (packMax K + 1)^6 * (K + 1)^3 := by unfold loadMax; ring
    _ ≤ 2^21 * (2^16 * (K + 1)^4)^6 * (K + 1)^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (packMax_le K) _))
    _ = 2^117 * (K + 1)^27 := by ring

end RR
