import Lifting.Sampling.Costs
import Lifting.Sampling.Bias

/-!
# From sparse sums of squares to a communication protocol

The common-support direction has no error loss. For individual supports,
a biased-product estimate bounds the budget of the whole representation.
Compression then gives a common support with arbitrarily small error.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset
open Balanced (Word)
open Arbitrary.Sparse
variable {X Y : Type} [Fintype X] [Fintype Y] {n d m : ℕ} (G : Gadget X Y)
  {p : Word n → ℝ} {ε η : ℝ}

def coefficient : ℝ := max 1 (lg (signTable G).rank)

omit [Fintype X] [Fintype Y] in
lemma coefficient_ge : 1 ≤ coefficient G := le_max_left _ _

omit [Fintype X] [Fintype Y] in
lemma coefficient_eq : coefficient G = lg (max 2 (signTable G).rank : ℕ) := by
  unfold coefficient
  generalize (signTable G).rank = r
  by_cases h : 2 ≤ r
  · rw [max_eq_right h, max_eq_right]
    rw [← lg_two]
    exact lg_mono (by norm_num) (by exact_mod_cast h)
  · have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl|rfl <;> norm_num [lg, logTwoPos.ne']

lemma selector_coefficient : coefficient selector = 1 := by
  rw [coefficient_eq, max_eq_left selector_sign_rank, Nat.cast_ofNat, lg_two]

lemma score_nn (d : ℕ) (hm : 1 ≤ m) : 0 ≤ score d m :=
  add_nonneg (Nat.cast_nonneg _) (lg_nonneg (by exact_mod_cast hm))

lemma cost_nn (s : Scope) (hp : Law p) (hε : 0 ≤ ε) : 0 ≤ cost G s p ε := by
  obtain ⟨d,m,h,he⟩ := cost_attained G s hp hε
  rw [he]
  exact score_nn d h.1

omit [Fintype X] [Fintype Y] in
lemma qubit_budget (d : ℕ) (hm : 1 ≤ m) :
    m * (max 2 (signTable G).rank)^d ≤ 2^⌈coefficient G * score d m⌉₊ := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm' : 0 < (m:ℝ) := by linarith
  let R := max 2 (signTable G).rank
  have hR : 0 < (R:ℝ) := by unfold R; positivity
  let k := ⌈coefficient G * score d m⌉₊
  suffices (m:ℝ) * (R:ℝ)^d ≤ (2:ℝ)^k by exact_mod_cast this
  rw [← lg_le_iff (by positivity) (by positivity), lg_mul hm' (by positivity),
    lg_pow hR,lg_pow (by norm_num),lg_two,mul_one]
  have hR' : lg R = coefficient G := (coefficient_eq G).symm
  rw [hR']
  refine le_trans ?_ (Nat.le_ceil _)
  rw [score,mul_add,mul_comm _ (d:ℝ),add_comm]
  exact add_le_add le_rfl (le_mul_of_one_le_left (lg_nonneg h) (coefficient_ge G))

/-- No increase in total variation, including when the target error is zero. -/
theorem joint_to_protocol [DecidableEq X] [DecidableEq Y] (hp : Law p) (hε : 0 ≤ ε) :
    Q (lift G p) ε ≤ ⌈coefficient G * U G p ε⌉₊ := by
  obtain ⟨d,m,⟨hm,h,hh,hn,he⟩,eq⟩ := cost_attained G .joint hp hε
  rw [U,eq]
  refine Q_le ⟨_,simulate G hh hn (qubit_budget G d hm),?_⟩
  rw [tv₂_lift]
  exact he

private lemma individual_size {D : ℝ} (hD : 1 ≤ D) (d : ℕ) (hm : 1 ≤ m)
    (hη : 0 < η) (hη' : η ≤ 1) :
    score d (jointSize ((m:ℝ)^2 * D^d) (η/2) + 1) ≤
      (10 + 3*lg D) * (score d m + lg (2/η)) := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hD' : 0 < D := zero_lt_one.trans_le hD
  have hB : 1 ≤ (m:ℝ)^2 * D^d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h) (one_le_pow₀ hD)
  have hj := lg_joint hB le_rfl (by positivity : 0 < η/2) (by linarith)
  rw [lg_mul (by positivity) (by positivity),lg_pow (by linarith),lg_pow hD' d,
    lg_div hη (by norm_num),lg_two,Nat.cast_ofNat] at hj
  have hx : lg (2/η) = 1 - lg η := by rw [lg_div (by norm_num) hη,lg_two]
  have hu := lg_slack hη hη'
  have h0 := lg_nonneg h
  have hd := lg_nonneg hD
  unfold score
  rw [hx] at hu ⊢
  nlinarith only [hj,hu,h0,hd,mul_nonneg hd h0,
    mul_nonneg hd (show 0 ≤ 1 - lg η by linarith),Nat.cast_nonneg (α:=ℝ) d]

theorem individual_to_joint :
    ∃ A : ℝ, 0 < A ∧ ∀ {n : ℕ} {p : Word n → ℝ} {ε η : ℝ},
      Law p → 0 ≤ ε → 0 < η → η ≤ 1 →
      U G p (ε+η) ≤ A * (S G p ε + lg (2/η)) := by
  obtain ⟨D,hD,hb⟩ := sparse_budget G
  have hD' := lg_nonneg hD
  refine ⟨10+3*lg D, by positivity, ?_⟩
  intro n p ε η hp hε hη hu
  obtain ⟨d,m,⟨hm,f,hf,h1,he⟩,eq⟩ := cost_attained G .individual hp hε
  have hν := base_law G (n:=n)
  obtain ⟨g,hg,herr⟩ := joint_compression (base G) hν.1 hν.2 (Nat.succ_pos _)
    (show 0 < η/2 by positivity) (hb hf h1)
  obtain ⟨l,hl,hn,ht⟩ := normalize _ p f hν h1.le hg (by positivity) herr
  rw [S,eq]
  refine le_trans ?_ (individual_size hD d hm hη hu)
  apply cost_le G
  exact ⟨Nat.succ_pos _,l,hl,hn,by linarith only [ht,he]⟩

/-- From the largest individual support to a communication bound.
The only extra error is the chosen compression allowance. -/
theorem individual_to_protocol [DecidableEq X] [DecidableEq Y] :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {p : Word n → ℝ} {ε η : ℝ},
      Law p → 0 ≤ ε → 0 < η → η ≤ 1 →
      (Q (lift G p) (ε+η) : ℝ) ≤ K * (S G p ε + lg (2/η)) := by
  obtain ⟨A,hA,h⟩ := individual_to_joint G
  have hc : 0 < coefficient G := zero_lt_one.trans_le (coefficient_ge G)
  refine ⟨coefficient G * A + 1,by positivity,?_⟩
  intro n p ε η hp hε hη hu
  have hh : 0 ≤ ε+η := by positivity
  have hn : 0 ≤ U G p (ε+η) := cost_nn G .joint hp hh
  have hs : 0 ≤ S G p ε := cost_nn G .individual hp hε
  have hb := mul_le_mul_of_nonneg_left (h hp hε hη hu) hc.le
  refine (Nat.cast_le (α:=ℝ) |>.mpr (joint_to_protocol G hp hh)).trans ?_
  refine (Nat.ceil_lt_add_one (mul_nonneg hc.le hn)).le.trans ?_
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add hb ((lg_slack hη hu).trans (le_add_of_nonneg_left hs))

end Arbitrary.Sampling
