/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Soft
public import Lifting.AM.UAM.Noise

/-!
# Sampling an approximately maximum score

The scores can depend arbitrarily on the player's input and on an auxiliary
split. Only their noise averages enter the softmax distribution.
-/

@[expose] public section

noncomputable section
namespace UAM.Bounded

open scoped Classical
variable {n b : ℕ} {τ : ℝ}

private lemma sample_tail (hb : 1 ≤ b) :
    (2:ℝ)^(b+1) * Real.exp (-100 * (b:ℝ)) ≤ 1 / (10^9 * (b:ℝ)^2) := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h2 : (b:ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  have he : (2:ℝ)^(b+1+b+b+30) ≤ Real.exp (100 * (b:ℝ)) := by
    have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      _ ≤ (Real.exp 1)^(b+1+b+b+30) := pow_le_pow_left₀ (by norm_num) ht _
      _ = Real.exp (((b+1+b+b+30 : ℕ):ℝ) * 1) := (Real.exp_natCast_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        linarith only [h1]
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  refine le_trans ?_ he
  conv_rhs => rw [pow_add, pow_add, pow_add]
  have hp := pow_le_pow_left₀ (by positivity) h2 2
  have hm : (10:ℝ)^9 * (b:ℝ)^2 ≤ 2^30 * ((2:ℝ)^b)^2 :=
    mul_le_mul (by norm_num) hp (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℝ)^(b+1))).trans_eq ?_
  ring

private lemma score_variation (hτ : 0 < τ) (hu : τ ≤ 1/100) (D : W n) (f : W n → ℝ)
    (hf : ∀ E, -1 ≤ f E ∧ f E ≤ 1) (b : ℕ) :
    (∑ t, (100000 * (b:ℝ) * smooth τ D f -
      100000 * (b:ℝ) * smooth τ (flip D t) f)^2) ≤ 10^13 * (b:ℝ)^2 / τ := by
  let g := fun E => (1:ℝ)/2 * (f E + 1)
  have hg : ∀ E, 0 ≤ g E ∧ g E ≤ 1 := by
    intro E
    unfold g
    constructor <;> linarith only [(hf E).1, (hf E).2]
  have hv := smooth_variation hτ (by linarith only [hu]) D g hg
  calc
    _ = (200000 * (b:ℝ))^2 * ∑ t, (smooth τ D g - smooth τ (flip D t) g)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [g, smooth_mul, smooth_add, smooth_const]
      ring
    _ ≤ (200000 * (b:ℝ))^2 * (1 / (τ*(1-τ))) :=
      mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (mul_pos hτ (by linarith only [hu])) hτ]
      have hh : 0 ≤ (b:ℝ)^2 * τ := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hu hh, hh]

variable {I : Type} [Fintype I] [Nonempty I]

def draw (b : ℕ) (τ : ℝ) (s : W n → I → W n → ℝ) (d x : W n) (i : I) : ℝ :=
  softmax (fun j => 100000 * (b:ℝ) * smooth τ d (s x j)) i

def Near (τ : ℝ) (s : W n → I → W n → ℝ) (d x : W n) (i : I) : Prop :=
  ∀ j, smooth τ d (s x j) ≤ smooth τ d (s x i) + 0.001

lemma draw_nonneg (b : ℕ) (τ : ℝ) (s : W n → I → W n → ℝ)
    (d x : W n) (i : I) : 0 ≤ draw b τ s d x i :=
  softmax_nonneg _ _

lemma draw_sum (b : ℕ) (τ : ℝ) (s : W n → I → W n → ℝ)
    (d x : W n) : ∑ i, draw b τ s d x i = 1 :=
  sum_softmax _

lemma draw_stable (_hb : 1 ≤ b) (hτ : 0 < τ) (hu : τ ≤ 1/100)
    (s : W n → I → W n → ℝ) (hs : ∀ x i E, -1 ≤ s x i E ∧ s x i E ≤ 1) (x : W n) :
    ∃ G : W n → Fin n → ℝ, (∀ d t, 0 ≤ G d t) ∧
      (∀ d, ∑ t, G d t ≤ 10^13 * (b:ℝ)^2 / τ) ∧
      ∀ d t, (∑ i, tri (draw b τ s d x i) (draw b τ s (flip d t) x i)) ≤
        G d t + G (flip d t) t := by
  let a (d : W n) (i : I) := 100000 * (b:ℝ) * smooth τ d (s x i)
  let G (d : W n) (t : Fin n) :=
    ∑ i, softmax (a d) i * (a d i - a (flip d t) i)^2
  refine ⟨G, fun d t => Finset.sum_nonneg fun i _ =>
    mul_nonneg (softmax_nonneg _ _) (sq_nonneg _), ?_, ?_⟩
  · intro d
    unfold G
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (score_variation hτ hu d _ (hs x i) b) (softmax_nonneg (a d) i))) ?_
    rw [← Finset.sum_mul, sum_softmax, one_mul]
  · intro d t
    have hf : flip (flip d t) t = d := by simp [flip]
    refine (softmax_tri_sharp (a d) (a (flip d t))).trans ?_
    unfold G
    rw [hf, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [add_mul, sub_sq_comm]

omit [Nonempty I] in
lemma draw_failure (hb : 1 ≤ b) (hc : Fintype.card I ≤ 2^(b+1)) (τ : ℝ)
    (s : W n → I → W n → ℝ) (d x : W n) :
    (∑ i, if Near τ s d x i then 0 else draw b τ s d x i) ≤
      1 / (10^9 * (b:ℝ)^2) := by
  calc
    _ ≤ ∑ _i : I, Real.exp (-100 * (b:ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (Real.exp_pos _).le
      · rename_i hn
        unfold Near at hn
        push Not at hn
        obtain ⟨j, hj⟩ := hn
        unfold draw
        refine (softmax_ratio _ _ j).trans (Real.exp_le_exp.mpr ?_)
        have h0 : (0:ℝ) ≤ b := by positivity
        linarith only [mul_le_mul_of_nonneg_left hj.le h0]
    _ ≤ (2:ℝ)^(b+1) * Real.exp (-100 * (b:ℝ)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.exp_pos _).le
    _ ≤ _ := sample_tail hb

end UAM.Bounded
