module

public import Lifting.PHCC.Sampling

@[expose] public section

/-!
# Degree budget for truncated counting

The recursion samples about 1/64 of the positions, retains counts below
t/16, and asks for one more bit of accuracy. The recursive call consumes
at most half of the degree budget when t exceeds the base-case cutoff.
-/

namespace PHCC

theorem tail_radius {t k : ℕ} (hk : 1 ≤ k) (ht : 4194304*k < t) :
    1024*(Nat.sqrt (t*k)+k) ≤ t := by
  have hs : 2048 * Nat.sqrt (t*k) ≤ t := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    nlinarith only [Nat.sqrt_le (t*k), Nat.mul_le_mul_left t ht.le]
  omega

theorem tail_shrink {t k : ℕ} (hk : 1 ≤ k) (ht : 4194304*k < t) :
    2*(Nat.sqrt (t/16*(k+1))+(k+1)) ≤ Nat.sqrt (t*k)+k := by
  have hs : 2048*k ≤ Nat.sqrt (t*k) := by
    rw [Nat.le_sqrt]
    nlinarith only [Nat.mul_le_mul_right k ht.le]
  have hd : 8 * (t/16*(k+1)) ≤ t*k := by
    have hh := Nat.mul_le_mul (Nat.div_mul_le_self t 16) (by omega : k+1 ≤ 2*k)
    nlinarith only [hh]
  have hb : 8 * Nat.sqrt (t/16*(k+1)) ≤ 3 * (Nat.sqrt (t*k) + 1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have hu := Nat.lt_succ_sqrt (t*k)
    simp only [Nat.succ_eq_add_one] at hu
    nlinarith only [hd, hu, Nat.sqrt_le (t/16*(k+1)), Nat.zero_le (t*k)]
  omega

end PHCC

/-!
# Estimating a Hamming weight near a threshold

Normalize a sample of M = ⌊n/64⌋+1 bits by the integer factor 64.
Its expected value after normalization lies between W and W + 64.
The permitted discrepancy grows with W once the threshold is far below W.
-/

namespace PHCC

private theorem sampling_mean {W n : ℕ} (hn : 0 < n) (hw : W ≤ n) :
    let μ := (W:ℝ) / n
    let M := n/64+1
    (W:ℝ) ≤ 64 * ((M:ℝ)*μ) ∧ 64 * ((M:ℝ)*μ) ≤ W + 64 := by
  let M := n/64+1
  have h₁ : (n:ℝ) ≤ 64*(M:ℝ) := by
    exact_mod_cast (show n ≤ 64*M by unfold M; omega)
  have h₂ : 64*(M:ℝ) ≤ (n:ℝ)+64 := by
    exact_mod_cast (show 64*M ≤ n+64 by unfold M; omega)
  have h₃ : (W:ℝ) ≤ n := by exact_mod_cast hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnn : (0:ℝ) ≤ W := by positivity
  change (W:ℝ) ≤ 64 * ((M:ℝ)*(W/n)) ∧ 64 * ((M:ℝ)*(W/n)) ≤ W + 64
  rw [← mul_assoc, ← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hn').mpr
    linarith only [mul_le_mul_of_nonneg_right h₁ hnn]
  · apply (div_le_iff₀ hn').mpr
    linarith only [mul_le_mul_of_nonneg_right h₂ hnn, h₃]

private theorem sampling_deviation {W t k u : ℕ} (hk : 1 ≤ k)
    (ht : 4194304*k < t) (hu : 1 ≤ u) (hcap : 1024*u ≤ t) (hsq : t*k ≤ u^2)
    {m : ℝ} (hmean : (W:ℝ) ≤ 64*m ∧ 64*m ≤ W+64) :
    ∃ T : ℝ, 0 < T ∧ 4 * (m+T) * ((k:ℝ)+2) ≤ T^2 ∧
      ∀ S : ℕ, |(S:ℝ)-m| < T →
        ((W ≤ 2*t ∧ W ≤ 64*S+256*u ∧ 64*S ≤ W+256*u) ∨
          (t ≤ W ∧ t+256*u ≤ 64*S)) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have htr : 4194304*(k:ℝ) < t := by exact_mod_cast ht
  have hur : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hc : 1024*(u:ℝ) ≤ t := by exact_mod_cast hcap
  have hsq' : (t:ℝ)*k ≤ (u:ℝ)^2 := by exact_mod_cast hsq
  obtain ⟨hl,hh⟩ := hmean
  by_cases hw : W ≤ 2*t
  · have hwr : (W:ℝ) ≤ 2*t := by exact_mod_cast hw
    refine ⟨2*u, by linarith, ?_, ?_⟩
    · have ha : m + 2*u ≤ (t:ℝ)/8 := by linarith
      have hb : (k:ℝ)+2 ≤ 3*k := by linarith
      have hmul := mul_le_mul ha hb (by positivity) (by positivity)
      linarith only [hmul,hsq',sq_nonneg (u:ℝ)]
    · intro S hS
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hS
      refine Or.inl ⟨hw,?_,?_⟩
      · exact_mod_cast (show (W:ℝ) ≤ 64*S+256*u by linarith)
      · exact_mod_cast (show 64*(S:ℝ) ≤ W+256*u by linarith)
  · have hwr : 2*(t:ℝ) < W := by exact_mod_cast lt_of_not_ge hw
    refine ⟨(W:ℝ)/256, by linarith, ?_, ?_⟩
    · have ha : m + W/256 ≤ (W:ℝ)/32 := by linarith
      have hb : (k:ℝ)+2 ≤ (W:ℝ)/8192 := by linarith
      have hmul := mul_le_mul ha hb (by positivity) (by positivity)
      linarith only [hmul]
    · intro S hS
      have h₁ := (abs_lt.mp hS).1
      refine Or.inr ⟨by omega,?_⟩
      exact_mod_cast (show (t:ℝ)+256*u ≤ 64*S by linarith)

/-- Count the sampled words whose rescaled estimate can lead to a
wrong answer in the truncated weight computation. -/
theorem tail_estimate {n t k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (ht : 4194304*k < t)
    (x : Bits n) :
    let W := ∑ i, (x i).toNat
    let r := 256*(Nat.sqrt (t*k)+k)
    2^(k+1) * (∑ w : Fin (n/64+1) → Fin n,
      let S := ∑ i, (x (w i)).toNat
      if ((W ≤ 2*t ∧ W ≤ 64*S+r ∧ 64*S ≤ W+r) ∨ (t ≤ W ∧ t+r ≤ 64*S)) then 0 else 1)
        ≤ Fintype.card (Fin (n/64+1) → Fin n) := by
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let W := ∑ i, (x i).toNat
  let u := Nat.sqrt (t*k)+k
  let M := n/64+1
  let μ := (W:ℝ)/n
  have hw : W ≤ n := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Bool.toNat_le (x i))
    simpa [W] using h
  have hsq : t*k ≤ u^2 := (Nat.lt_succ_sqrt' (t*k)).le.trans
    (Nat.pow_le_pow_left (by unfold u; omega) 2)
  obtain ⟨T,hT,hb,hgood⟩ := sampling_deviation hk ht (by unfold u; omega : 1 ≤ u)
    (tail_radius hk ht) hsq (sampling_mean hn hw)
  have hμ : μ = (∑ i, ((x i).toNat : ℝ)) / Fintype.card (Fin n) := by
    simp [μ,W]
  have h := finite_tail_binary (k:=k+1) (fun i => (x i).toNat) (fun i => Bool.toNat_le _)
    (by decide) (Nat.succ_pos (n/64)) hμ hT (by
      simp only [Nat.cast_add,Nat.cast_one,Nat.succ_eq_add_one,mul_one,add_assoc,one_add_one_eq_two] at hb ⊢
      exact hb)
  refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)).trans h
  intro w _
  by_cases hdev : T ≤ |(∑ j, ((x (w j)).toNat:ℝ)) - (M:ℝ)*μ|
  · rw [ite_eq_left hdev]
    dsimp only
    split <;> omega
  · have hs := hgood (∑ i, (x (w i)).toNat) (by rw [Nat.cast_sum]; exact lt_of_not_ge hdev)
    dsimp only
    rw [ite_eq_left hs]
    exact Nat.zero_le _

end PHCC
