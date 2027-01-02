module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Stopping a branching attempt process

This file proves the stopping argument of Section 4. Fix a terminal word and a unit
vector. For a node, `mass` is its propagated quadratic form in this direction, and
`cap` is a uniform operator norm bound. All times are measured from the root, so
the stopping threshold is 1/8. The inputs to the stopping argument are the local
estimates (4), (5), conservation and the cost of the last synchronization cut.

The proof does not need an enumeration of paths or disjointness hypotheses on the
states. Equal states reached along multiple paths contribute with multiplicity.
-/

namespace SmoothLift.Tree

noncomputable section

/-- Exponential loss on the cut after interval i (in root units). -/
def discard (i : ℕ) : ℝ := Real.exp (-32 * Real.sqrt 2 ^ i)

lemma discard_le (i : ℕ) : discard i ≤ 1 / 32 * (1 / 4 : ℝ)^i := by
  have hs : (1 + 1 / 4 : ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hb : 1 + (i : ℝ) * (1 / 4) ≤ Real.sqrt 2 ^ i :=
    (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1 / 4) i).trans
      (pow_le_pow_left₀ (by norm_num) hs i)
  have h32 : Real.exp (-32) ≤ 1 / 32 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 32])
  have h8 : Real.exp (-8) ≤ 1 / 4 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 8])
  calc
    _ ≤ Real.exp (-32 + i * (-8 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-32) * Real.exp (-8)^i := by rw [Real.exp_add, Real.exp_natCast_mul]
    _ ≤ _ := mul_le_mul h32 (pow_le_pow_left₀ (Real.exp_pos _).le h8 _) (by positivity)
      (by norm_num)

lemma weighted_discard_sum (m : ℕ) :
    ∑ i : Fin m, (2 : ℝ)^(i.val+2) * discard i.val ≤ 1/4 := by
  have hg : ∑ i : Fin m, (1/2 : ℝ)^i.val = 2 - 2 * (1/2 : ℝ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin m, (1/2 : ℝ)^i.val) + (1/2 : ℝ)^m = _
      rw [ih, pow_succ]
      ring
  calc
    _ ≤ ∑ i : Fin m, 1 / 8 * (1/2 : ℝ)^i.val := by
      apply Finset.sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_left (discard_le i.val) (by positivity :
        (0:ℝ) ≤ 2^(i.val + 2))).trans (le_of_eq ?_)
      rw [pow_add, show (1/2 : ℝ) = 2 * (1 / 4) by norm_num, mul_pow]
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, hg]
      linarith [show (0:ℝ) ≤ (1/2)^m by positivity]

lemma discard_sum (m : ℕ) : ∑ i : Fin m, discard i.val ≤ 1/4 := by
  refine le_trans (Finset.sum_le_sum ?_) (weighted_discard_sum m)
  intro i _
  exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by norm_num))

/-- Estimate (4) from the individual child norm bounds. -/
lemma attempt_decay {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (B : Fin (m+1) → ℝ) (h0 : B 0 ≤ M / 4)
    (hi : ∀ i : Fin m, B i.succ ≤ discard i.val * M) :
    ∑ i, B i ≤ (1/2) * M := by
  rw [Fin.sum_univ_succ]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.sum_mul] at h
  linarith [mul_le_mul_of_nonneg_right (discard_sum m) hM]

/-- Estimate (5) after propagation and testing. Elapsed times are upper
bounded by the sums of the successive dyadic step lengths. -/
lemma attempt_delay {m : ℕ} {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N)
    (A t : Fin (m+1) → ℝ) (hA : ∀ i, 0 ≤ A i)
    (h0 : A 0 ≤ P) (ht0 : t 0 ≤ 1 / (32 * N))
    (hi : ∀ i : Fin m, A i.succ ≤ discard i.val * P)
    (hti : ∀ i : Fin m, t i.succ ≤ 2^(i.val+2) / (32 * N)) :
    ∑ i, t i * A i ≤ 1 / (16 * N) * P := by
  rw [Fin.sum_univ_succ]
  have hfirst := mul_le_mul ht0 h0 (hA 0) (by positivity)
  have htail :
      (∑ i : Fin m, t i.succ * A i.succ) ≤
        (∑ i : Fin m, (2:ℝ)^(i.val+2) * discard i.val) * (1 / (32 * N) * P) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    refine (mul_le_mul (hti i) (hi i) (hA _) (by positivity)).trans (le_of_eq ?_)
    ring
  have htail' := htail.trans (mul_le_mul_of_nonneg_right (weighted_discard_sum m)
    (by positivity))
  refine (add_le_add hfirst htail').trans ?_
  field_simp
  linarith

/-- A finite-branching system of attempts. Only live nodes need to satisfy the
branching conditions. Zero-mass dummy children can pad shorter lists. -/
structure Model (σ ι : Type*) [Fintype ι] where
  child : σ → ι → σ
  elapsed : σ → ℝ
  mass : σ → ℝ
  cap : σ → ℝ
  raw : σ → ℝ
  kept : σ → ℝ
  elapsed_nonneg : ∀ x, 0 ≤ elapsed x
  mass_nonneg : ∀ x, 0 ≤ mass x
  mass_cap : ∀ x, mass x ≤ cap x
  kept_nonneg : ∀ x, elapsed x < 1 / 8 → 0 ≤ kept x
  kept_le : ∀ x, elapsed x < 1 / 8 → kept x ≤ raw x
  conserve : ∀ x, elapsed x < 1 / 8 → raw x + ∑ i, mass (child x i) = mass x
  decay : ∀ x, elapsed x < 1 / 8 → ∑ i, cap (child x i) ≤ (1 / 2) * cap x

namespace Model

variable {σ ι : Type*} [Fintype ι] (M : Model σ ι)

/-- At a live node, `collect` adds the current reward and all child rewards.
At the time threshold and at the depth threshold nothing more is rewarded. -/
def collect (reward : σ → ℝ) : ℕ → σ → ℝ
  | 0, _ => 0
  | t + 1, x =>
      if M.elapsed x < 1 / 8 then
        reward x + ∑ i, collect reward t (M.child x i)
      else 0

lemma cap_nonneg (x : σ) : 0 ≤ M.cap x :=
  (M.mass_nonneg x).trans (M.mass_cap x)

/-- In particular the inputs to the synchronization cuts have total Gram
bounded by the starting Gram, when tested at the fixed terminal word and vector. -/
theorem collect_bounds (t : ℕ) (x : σ) :
    0 ≤ M.collect M.kept t x ∧
    M.collect M.kept t x ≤ M.collect M.raw t x ∧
    M.collect M.raw t x ≤ M.mass x := by
  induction t generalizing x with
  | zero => exact ⟨le_rfl, le_rfl, M.mass_nonneg x⟩
  | succ t ih =>
    rw [collect, collect]
    by_cases h : M.elapsed x < 1 / 8
    · simp only [ite_eq_left h]
      refine ⟨add_nonneg (M.kept_nonneg x h) (Finset.sum_nonneg fun i _ =>
                (ih (M.child x i)).1), ?_, ?_⟩
      · exact add_le_add (M.kept_le x h)
          (Finset.sum_le_sum fun i _ => (ih (M.child x i)).2.1)
      · exact (add_le_add le_rfl
          (Finset.sum_le_sum fun i _ => (ih (M.child x i)).2.2)).trans
            (M.conserve x h).le
    · simp only [ite_eq_right h]
      exact ⟨le_rfl, le_rfl, M.mass_nonneg x⟩

/-- Uniform bounds on the delay and synchronization loss in one attempt. -/
structure Charges (delay sync : ℝ) : Prop where
  delay_nonneg : 0 ≤ delay
  sync_nonneg : 0 ≤ sync
  timeCost : ∀ x, M.elapsed x < 1 / 8 →
    ∑ i, (M.elapsed (M.child x i) - M.elapsed x) * M.mass (M.child x i) ≤
      delay * M.mass x
  syncCost : ∀ x, M.elapsed x < 1 / 8 → M.raw x - M.kept x ≤ sync * M.mass x

/-- General stopping estimate. The term `8 * elapsed` pays for time stops,
and the geometrically decaying cap pays for depth stops. -/
theorem stop_loss {delay sync : ℝ} (H : M.Charges delay sync) (t : ℕ) (x : σ) :
    M.mass x - M.collect M.kept t x ≤
      (8 * M.elapsed x + t * (8 * delay + sync)) * M.mass x +
      (1 / 2 : ℝ)^t * M.cap x := by
  have hd := H.delay_nonneg
  have hs := H.sync_nonneg
  induction t generalizing x with
  | zero =>
    simp only [collect, Nat.cast_zero, zero_mul, add_zero, sub_zero, pow_zero, one_mul]
    exact (M.mass_cap x).trans
      (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (M.elapsed_nonneg x))
        (M.mass_nonneg x)))
  | succ t ih =>
    rw [collect]
    have hm := M.mass_nonneg x
    have hc := M.cap_nonneg x
    have he := M.elapsed_nonneg x
    by_cases hx : M.elapsed x < 1 / 8
    · rw [ite_eq_left hx]
      let A := 8 * M.elapsed x + (t : ℝ) * (8 * delay + sync)
      let B := (1 / 2 : ℝ)^t
      have ha : 0 ≤ A := by unfold A; positivity
      have hb : 0 ≤ B := by unfold B; positivity
      have hk : (∑ i, M.mass (M.child x i)) ≤ M.mass x := by
        linarith [M.conserve x hx, M.kept_le x hx, M.kept_nonneg x hx]
      have hsum :
          (∑ i, (M.mass (M.child x i) - M.collect M.kept t (M.child x i))) ≤
            A * (∑ i, M.mass (M.child x i)) +
            8 * (∑ i, (M.elapsed (M.child x i) - M.elapsed x) * M.mass (M.child x i)) +
            B * (∑ i, M.cap (M.child x i)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        refine (ih (M.child x i)).trans (le_of_eq ?_)
        unfold A B
        ring
      have hsum' := hsum.trans (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hk ha)
          (mul_le_mul_of_nonneg_left (H.timeCost x hx) (by norm_num : (0:ℝ) ≤ 8)))
        (mul_le_mul_of_nonneg_left (M.decay x hx) hb))
      rw [Finset.sum_sub_distrib] at hsum'
      unfold A B at hsum'
      rw [Nat.cast_succ, pow_succ]
      linarith only [hsum', M.conserve x hx, H.syncCost x hx]
    · rw [ite_eq_right hx, sub_zero]
      have h1 : (1:ℝ) ≤ 8 * M.elapsed x + ((t+1 : ℕ) : ℝ) * (8 * delay + sync) :=
        (show (1:ℝ) ≤ 8 * M.elapsed x by linarith).trans (le_add_of_nonneg_right (by positivity))
      exact (le_mul_of_one_le_left hm h1).trans (le_add_of_nonneg_right (by positivity))

/-- Estimate at the root for the paper's choice of depth. -/
theorem relative_approximation (N : ℕ) (hN : 0 < N)
    (H : M.Charges (1 / (16 * N : ℝ)) (Real.exp (-32 * N)))
    (x : σ) (hx : M.elapsed x = 0) (hcap : M.cap x ≤ 1) :
    0 ≤ M.mass x - M.collect M.kept (N / 4096) x ∧
    M.mass x - M.collect M.kept (N / 4096) x ≤
      (1 / 64 : ℝ) * M.mass x + (1 / 2 : ℝ)^(N / 4096) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht : ((N / 4096 : ℕ) : ℝ) * 4096 ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N 4096
  have he : Real.exp (-32 * N) ≤ 1 / (N : ℝ) := by
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ hn (by linarith [Real.add_one_le_exp (32 * N)])
  have coeff : 8 * M.elapsed x + ((N / 4096 : ℕ) : ℝ) *
      (8 * (1 / (16 * N : ℝ)) + Real.exp (-32 * N)) ≤ 1 / 64 := by
    rw [hx, mul_zero, zero_add]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
      (Nat.cast_nonneg (N / 4096) : (0:ℝ) ≤ _)).trans ?_
    field_simp
    linarith
  obtain ⟨_, h₁, h₂⟩ := M.collect_bounds (N / 4096) x
  refine ⟨sub_nonneg.mpr (h₁.trans h₂), (M.stop_loss H _ x).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right coeff (M.mass_nonneg x))
    (mul_le_of_le_one_right (by positivity) hcap)

end Model
end
end SmoothLift.Tree
