/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Base

/-! Adaptive stability for finite transcript trees.

The potential is triangular discrimination, with the convention that two zero
masses contribute zero. Its increment is bounded by four times the divergence of the
message kernels times the smaller of the two incoming masses. This lets us
charge each component of a local bound to its own endpoint.
-/

@[expose] public section

namespace UAM
noncomputable section

variable {M : Type} [Fintype M] {n : ℕ}

theorem sum_transcript_succ {r : ℕ} (f : (Fin (r+1) → M) → ℝ) :
    ∑ z, f z = ∑ i : M, ∑ z : Fin r → M, f (Fin.cons i z) := by
  rw [← (Fin.consEquiv (fun _ : Fin (r+1) => M)).sum_comp f, Fintype.sum_prod_type]
  rfl

omit [Fintype M] in
theorem run_cons (K : List M → M → ℝ) (h : List M) (r : ℕ) (i : M) (z : Fin r → M) :
    run K h (r+1) (Fin.cons i z) = K h i * run K (i :: h) r z := by
  simp [run]

omit [Fintype M] in
theorem run_nonneg (K : List M → M → ℝ) (hK : ∀ h i, 0 ≤ K h i)
    (h : List M) (r : ℕ) (z : Fin r → M) : 0 ≤ run K h r z := by
  induction r generalizing h with
  | zero => simp [run]
  | succ r ih =>
    rw [run]
    exact mul_nonneg (hK _ _) (ih _ _)

theorem run_sum (K : List M → M → ℝ) (hK : ∀ h, ∑ i, K h i = 1)
    (h : List M) (r : ℕ) : ∑ z, run K h r z = 1 := by
  induction r generalizing h with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ r ih =>
    rw [sum_transcript_succ]
    simp only [run_cons, ← Finset.mul_sum, ih, mul_one]
    exact hK _

private lemma tri_zero_x (x : ℝ) : tri 0 x = x := by
  unfold tri
  by_cases h : x = 0
  · simp [h]
  · rw [zero_sub, neg_sq, zero_add, sq, mul_div_cancel_right₀ _ h]

private lemma tri_x_zero (x : ℝ) : tri x 0 = x := by
  unfold tri
  by_cases h : x = 0
  · simp [h]
  · rw [sub_zero, add_zero, sq, mul_div_cancel_right₀ _ h]

/-- An upper bound on the tangent-plane remainder at positive incoming masses. -/
private lemma tri_tangent (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let d := (p - q) / (p + q)
    tri (p*a) (q*b) ≤ 2*d*(p*a - q*b) - d^2*(p*a + q*b) + 4*min p q*tri a b := by
  dsimp
  rcases (add_nonneg ha hb).eq_or_lt with hz | hab
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb', tri]
  have hmin := lt_min hp hq
  have hlow : min p q * (a+b) ≤ p*a + q*b := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left p q) ha)
      (mul_le_mul_of_nonneg_right (min_le_right p q) hb)
  have hpq : 0 < p*a + q*b := (mul_pos hmin hab).trans_le hlow
  have hm : p*q/(p+q) ≤ min p q := by
    apply le_min <;> rw [div_le_iff₀ (add_pos hp hq)] <;> nlinarith
  have hrem : 4 * (p*q/(p+q))^2 * (a-b)^2 / (p*a+q*b) ≤
              4 * (min p q)^2 * (a-b)^2 / (min p q * (a+b)) := by
    apply div_le_div₀ (by positivity) _ (mul_pos hmin hab) hlow
    gcongr
  rw [show 4*min p q*tri a b = 4 * (min p q)^2 * (a-b)^2 / (min p q * (a+b)) by
    unfold tri
    field_simp]
  refine le_trans ?_ (add_le_add_right hrem _)
  apply le_of_eq
  unfold tri
  field_simp
  ring

/-- Prefix inequality, including vanishing probabilities. -/
theorem tri_step (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (a b : M → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsa : ∑ i, a i = 1) (hsb : ∑ i, b i = 1) :
    ∑ i, tri (p*a i) (q*b i) ≤ tri p q + 4 * min p q * ∑ i, tri (a i) (b i) := by
  rcases hp.eq_or_lt with h|hp
  · subst p
    simp only [zero_mul, tri_zero_x, min_eq_left hq, ← Finset.mul_sum, hsb,
      mul_one, mul_zero, add_zero, le_refl]
  rcases hq.eq_or_lt with h|hq
  · subst q
    simp only [zero_mul, tri_x_zero, min_eq_right hp.le, ← Finset.mul_sum, hsa,
      mul_one, mul_zero, add_zero, le_refl]
  refine le_trans (Finset.sum_le_sum (fun i _ => tri_tangent p q (a i) (b i)
    hp hq (ha i) (hb i))) ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsa, hsb, mul_one]
  apply le_of_eq
  congr 1
  unfold tri
  field_simp
  ring

/-- The total expected budget over all visited prefixes, from one endpoint only. -/
def treeCost (K : List M → M → ℝ) (F : Fin n → List M → ℝ) (h : List M) :
    ℕ → Fin n → ℝ
  | 0, _ => 0
  | r+1, t => 4 * F t h + ∑ i, K h i * treeCost K F (i :: h) r t

private theorem treeCost_nonneg (K : List M → M → ℝ) (F : Fin n → List M → ℝ)
    (hK : ∀ h i, 0 ≤ K h i) (hF : ∀ t h, 0 ≤ F t h)
    (h : List M) (r : ℕ) (t : Fin n) :
    0 ≤ treeCost K F h r t := by
  induction r generalizing h with
  | zero => simp [treeCost]
  | succ r ih =>
    rw [treeCost]
    exact add_nonneg (mul_nonneg (by norm_num) (hF t h))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hK h i) (ih _))

private theorem treeCost_sum (K : List M → M → ℝ) (F : Fin n → List M → ℝ)
    (hK : ∀ h i, 0 ≤ K h i) (hKs : ∀ h, ∑ i, K h i = 1)
    (B : ℝ) (hFs : ∀ h, ∑ t, F t h ≤ B) (h : List M) (r : ℕ) :
    ∑ t, treeCost K F h r t ≤ 4 * r * B := by
  induction r generalizing h with
  | zero => simp [treeCost]
  | succ r ih =>
    simp only [treeCost, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (hFs h) (by norm_num : (0:ℝ) ≤ 4))
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih (i :: h)) (hK h i))) ?_
    rw [← Finset.sum_mul, hKs]
    push_cast
    linarith

private theorem treeCost_tri (K Q : List M → M → ℝ) (F H : Fin n → List M → ℝ)
    (t : Fin n)
    (hK : ∀ h i, 0 ≤ K h i) (hQ : ∀ h i, 0 ≤ Q h i)
    (hKs : ∀ h, ∑ i, K h i = 1) (hQs : ∀ h, ∑ i, Q h i = 1)
    (hF : ∀ h, 0 ≤ F t h) (hH : ∀ h, 0 ≤ H t h)
    (htri : ∀ h, ∑ i, tri (K h i) (Q h i) ≤ F t h + H t h)
    (h : List M) (r : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∑ z, tri (p * run K h r z) (q * run Q h r z)
      ≤ tri p q + (p * treeCost K F h r t + q * treeCost Q H h r t) := by
  induction r generalizing h p q with
  | zero => rw [Fintype.sum_unique]; simp only [run, treeCost, mul_one, mul_zero, add_zero, le_refl]
  | succ r ih =>
    rw [sum_transcript_succ]
    simp only [run_cons, ← mul_assoc]
    refine le_trans (Finset.sum_le_sum fun i _ => ih (i :: h) (p * K h i) (q * Q h i)
      (mul_nonneg hp (hK h i)) (mul_nonneg hq (hQ h i))) ?_
    have h1 := tri_step p q hp hq (K h) (Q h) (hK h) (hQ h) (hKs h) (hQs h)
    have h2 := mul_le_mul_of_nonneg_left (htri h)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (le_min hp hq))
    have h3 := mul_le_mul_of_nonneg_right (min_le_left p q) (hF h)
    have h4 := mul_le_mul_of_nonneg_right (min_le_right p q) (hH h)
    simp only [treeCost, Finset.sum_add_distrib, mul_add, Finset.mul_sum, ← mul_assoc]
    linarith

/-- A local bound with summable charges at each fixed history gives four times this
bound times the number of rounds for the complete transcript law. -/
theorem tree_bound (K : W n → List M → M → ℝ) (F : W n → Fin n → List M → ℝ)
    (B : ℝ) (r : ℕ)
    (hK : ∀ D h i, 0 ≤ K D h i)
    (hKs : ∀ D h, ∑ i, K D h i = 1)
    (hF : ∀ D t h, 0 ≤ F D t h)
    (hFs : ∀ D h, ∑ t, F D t h ≤ B)
    (htri : ∀ D t h, ∑ i, tri (K D h i) (K (flip D t) h i) ≤ F D t h + F (flip D t) t h) :
    ∃ G : W n → Fin n → ℝ, (∀ D t, 0 ≤ G D t) ∧
      (∀ D, ∑ t, G D t ≤ 4 * r * B) ∧
      (∀ D t, ∑ z, tri (run (K D) [] r z) (run (K (flip D t)) [] r z)
        ≤ G D t + G (flip D t) t) := by
  refine ⟨fun D t => treeCost (K D) (F D) [] r t,
    fun D t => treeCost_nonneg (K D) (F D) (hK D) (hF D) [] r t,
    fun D => treeCost_sum (K D) (F D) (hK D) (hKs D) B (hFs D) [] r, ?_⟩
  intro D t
  simpa only [one_mul, show tri 1 1 = 0 by norm_num [tri], zero_add] using
    treeCost_tri (K D) (K (flip D t)) (F D) (F (flip D t)) t
      (hK D) (hK (flip D t)) (hKs D) (hKs (flip D t))
      (hF D t) (hF (flip D t) t) (htri D t) [] r 1 1 (by norm_num) (by norm_num)

end
end UAM
