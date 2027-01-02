import Lifting.Revision.CliqueNodes
import Lifting.Analytic.SlackModel

/-! Uniform-norm obstruction for SOS approximation of the odd clique slack. -/
noncomputable section
namespace OddMid
open Finset Balanced Balanced.Swap CliqueLP
open scoped BigOperators Classical

variable {n d m : ℕ}

private lemma layer_exists {k : ℕ} (hk : k ≤ n) :
    ∃ z : Word n, signs z = (n:ℝ) - 2*k := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin n)).card by simpa)
  let z : Word n := fun i => decide (i ∈ s)
  have hf : univ.filter (fun i => z i = true) = s := by ext i; simp [z]
  exact ⟨z, by rw [signs,sum_signs,hf,hs]⟩

lemma grid_layers (ho : Odd n) (hn : 20*m*d + 1 ≤ n) (i : Grid.Ix d) :
    ∃ z : Word n, signs z = - Grid.arg m d i := by
  have he := Nat.odd_iff.mp ho
  have he' : (n:ℝ) = 2 * ↑(n/2:ℕ) + 1 := by exact_mod_cast (show n = 2 * (n/2) + 1 by omega)
  cases i with
  | none =>
    obtain ⟨z,hz⟩ := layer_exists (n:=n) (Nat.div_le_self n 2)
    exact ⟨z, by rw [hz,Grid.arg]; linarith⟩
  | some i =>
    have hi : 10*m*i.val ≤ 10*m*(2*d) := Nat.mul_le_mul_left _ (by omega)
    rw [show 10*m*(2*d) = 20*m*d by ring] at hi
    rw [show 20*m*d = 2*(10*m*d) by ring] at hn hi
    let k := n/2 + 1 + 10*m*i.val - 10*m*d
    obtain ⟨z,hz⟩ := layer_exists (show k ≤ n by unfold k; omega)
    have hk : (k:ℝ) + 10*m*d = ↑(n/2:ℕ) + 1 + 10*m*i.val := by
      exact_mod_cast (show k + 10*m*d = n/2 + 1 + 10*m*i.val by unfold k; omega)
    exact ⟨z, by rw [hz,Grid.arg,Grid.t,Grid.b]; linarith⟩

theorem grid_bound (ho : Odd n) (hm : 1 ≤ m) (hn : 20*m*d + 1 ≤ n)
    {f : Word n → ℝ} {M : ℝ} (hf : DegreeLT (d+d) f) (hM : ∀ z, |f z| ≤ M) :
    |eval f| ≤ (1 + 1/(m:ℝ)^2) * M := by
  have h₁ : d ≤ m*d := Nat.le_mul_of_pos_left d hm
  have h₂ : 2*d ≤ n := by rw [Nat.mul_assoc] at hn; omega
  have h : DegreeLT (2*d+1) f := by
    clear hM
    induction hf with
    | zero => exact .zero
    | depends s hs f h => exact .depends _ (by omega) _ h
    | add _ _ ih ig => exact .add ih ig
    | smul a _ ih => exact .smul a ih
  choose z hz using grid_layers ho hn
  obtain ⟨hp,ht⟩ := Grid.tv hm d
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul,abs_of_pos hp,← reproduce_layer _ _ _ z
    (Grid.moments hm d) hz h₂ (span_degree h), ← mul_assoc]
  apply (abs_sum_le_sum_abs _ _).trans
  have hM' : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => false))
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hM')
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_expect_le _ _).trans
    (expect_le univ_nonempty (fun _ _ => hM _))) (abs_nonneg _)

/-- The error is necessarily within O(1/m²) of 1 once 20md+1 ≤ n. -/
theorem uniform_gap (ho : Odd n) (hm : 1 ≤ m) (hd : 2 ≤ d) (hn : 20*m*d+1 ≤ n)
    {q : Word n → ℝ} {M : ℝ} (hq : SOS d q)
    (he : ∀ z, |(signs z ^ 2 - 1) - q z| ≤ M) :
    1 ≤ (1 + 1/(m:ℝ)^2) * M := by
  have h₁ : d ≤ m*d := Nat.le_mul_of_pos_left d hm
  have h₂ : 4*d ≤ n := by rw [Nat.mul_assoc] at hn; omega
  have hd' : DegreeLT (d+d) (fun z : Word n => (signs z ^ 2 - 1) - q z) := by
    have hs := signs_degree (n:=n) hd
    have ha : DegreeLT (d+d) (fun _ : Word n => -1) :=
      .depends ∅ (by simp; omega) _ (fun _ _ _ => rfl)
    simpa only [sq,neg_one_mul,sub_eq_add_neg] using
      ((hs.mul hs).add ha).add ((sos_degree hq).smul (-1))
  have hpos : 0 ≤ eval q := by
    cases d with
    | zero => omega
    | succ k => exact eval_pos (by omega) hq
  refine le_trans ?_ (grid_bound ho hm hn hd' he)
  rw [eval_sub,eval_sub,eval_square (by omega),eval_const]
  linarith [neg_le_abs (0 - 1 - eval q)]

end OddMid
