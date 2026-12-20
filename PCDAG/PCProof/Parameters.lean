import PCProof.Basic

/-!
# The common-selector budget

At k = 2^(64a) the loss from the number of boxes, the choice of child
patterns, and the union bound over the nodes is strictly smaller than
the savings from the moment cutoff. Everything here is over naturals.
-/

namespace PCL

theorem count_budget {a n s M : ℕ} (ha : 0 < a) (hn : 2*a ≤ n)
    (hs : s ≤ 2^n) (hM : M ≤ (2^(64*a))^(n/(16*a)) * 16^n) :
    (s*s*M) * (2*M*2^n*(2^(64*a))^(n-n/a)*2^n*(2^(64*a))^(n/(16*a))) <
      (2^(64*a))^n := by
  have hf : 64*a*(n/(16*a)) ≤ 4*n := by
    rw [show 64*a = 4*(16*a) by ring, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le n (16*a))
  have hd : 32*n ≤ 64*a*(n/a) := by
    have hp : n % a < a := Nat.mod_lt _ ha
    have hq : n % a + a*(n/a) = n := Nat.mod_add_div _ _
    rw [Nat.mul_assoc]
    omega
  have hm : M ≤ 2^(8*n) := by
    refine hM.trans ?_
    rw [show (16:ℕ)^n = 2^(4*n) by rw [pow_mul, show (2:ℕ)^4 = 16 by decide], ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hbudget : 2*n + 2*(8*n) + 1 + n + 64*a*(n-n/a) + n + 64*a*(n/(16*a)) <
      64*a*n := by
    have hsum : 64*a*(n-n/a) + 64*a*(n/a) = 64*a*n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.div_le_self n a)]
    omega
  calc
    _ ≤ ((2^n)*(2^n)*(2^(8*n))) *
        (2*(2^(8*n))*2^n*(2^(64*a))^(n-n/a)*2^n*(2^(64*a))^(n/(16*a))) := by
          gcongr
    _ < _ := by
      rw [show (2:ℕ) * 2^(8*n) = 2^(1+8*n) by rw [pow_add,pow_one]]
      simp only [← pow_mul, ← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      omega

end PCL
