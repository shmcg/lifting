import Lifting.Strengthening.CliqueModel
import Lifting.Arbitrary.PositiveTable
import Lifting.Arbitrary.BalancedCase
import Lifting.Arbitrary.Fiber
import Lifting.Balanced.PositiveFourier

/-! Lower bound via the four-letter balanced gadget, the repository's
Fourier ℓ₁ approximation theorem and the balanced-urn functional. -/
noncomputable section
namespace CliqueLP
open Finset Balanced Balanced.Positive
open scoped BigOperators Classical

variable {n m k : ℕ} {a C c : ℝ}

def sign4 (x y : V) : ℝ := sgn (x.1 ^^ y.1 ^^ (x.2 && y.2))

def four : Gadget V V where
  g := sign4
  sign := by intro x y; unfold sign4 sgn; split <;> simp
  row := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;>
      norm_num [Fintype.expect_eq_sum_div_card,V,Fintype.sum_prod_type,sign4,sgn]
  col := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;>
      norm_num [Fintype.expect_eq_sum_div_card,V,Fintype.sum_prod_type,sign4,sgn]

theorem four_rank : 2 ≤ (Matrix.of four.g).rank := by
  apply (not_factorable_iff_rank four).mp
  rintro ⟨a,b,_,_,h⟩
  let x : V := (false,false)
  let y : V := (false,true)
  have he : four.g x x * four.g y y = four.g x y * four.g y x := by simp_rw [h]; ring
  norm_num [x,y,four,sign4,sgn] at he

def G := Arbitrary.ofBalanced four

theorem recovered :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Arbitrary.ConicalTable G C c := by
  obtain ⟨p,r,B,hp,_,hr,hB,_,H⟩ := (exists_positive_fourier_iff_rank four).mpr four_rank
  exact ⟨B,Real.log r,hB,Real.log_pos hr,Arbitrary.conicalTable_of_conical hp hr hB
    ((Arbitrary.ofBalanced_conical_iff four r p B).mpr H)⟩

def gadgetCut (y : Choice n) : Cut n := fun i v => G.g v (y i)

def M (a : ℝ) (x y : Choice n) : ℝ := slack a (selected x (gadgetCut y))

lemma profile_M (a : ℝ) : Arbitrary.profile G (M (n:=n) a) = slack a := by
  funext z
  rw [Arbitrary.profile_eq_fiber]
  calc
    _ = 𝔼 _ ∈ Arbitrary.fiber G z, slack a z := by
      refine expect_congr rfl (fun t ht => ?_)
      have he : selected t.1 (gadgetCut t.2) = z := funext (mem_filter.mp ht).2
      rw [M,he]
    _ = _ := expect_const (Arbitrary.fiber_nonempty G z) _

lemma LP.approx (P : LP n a m) (H : Arbitrary.ConicalTable G C c)
    (hk : 0 < k) (ha : a ≤ (n:ℝ)^2) :
    ∃ q : Word n → ℝ, Conical (2*k) q ∧
      (∑ s, |fourier (fun z => slack a z - q z) s|) ≤
        C * Real.exp (-c * (2*k)) * (((m:ℝ)+1) * (5*(n:ℝ)^2)) := by
  let A : Fin (m+1) → Choice n → ℝ := Fin.cons
    (fun x => 4 * P.constant x) (fun i x => 4 * P.weight x i)
  let B : Fin (m+1) → Choice n → ℝ := Fin.cons
    (fun _ => 1) (fun i y => P.row i (P.point (gadgetCut y)))
  have hA : ∀ i x, 0 ≤ A i x := by
    intro i x
    cases i using Fin.cases with
    | zero => simpa [A] using P.constant_nonneg x
    | succ i => simpa [A] using P.weight_nonneg x i
  have hB : ∀ i y, 0 ≤ B i y := by
    intro i y
    cases i using Fin.cases with
    | zero => simp [B]
    | succ i => simpa [B] using P.feasible i (gadgetCut y)
  have h (x y : Choice n) : M a x y = ∑ i, A i x * B i y := by
    simp [M,P.factors,Fin.sum_univ_succ,A,B]
  have hu (x y : Choice n) : M a x y ≤ 5*(n:ℝ)^2 :=
    (slack_le _ _).trans (by linarith)
  obtain ⟨q,hq,he⟩ := H n (m+1) (2*k) (by omega) (M a) A B hA hB h _
    (by positivity) hu
  refine ⟨q,hq,?_⟩
  simpa [profile_M] using he

lemma test_slack (hn : 3 ≤ n) (ha : 0 ≤ a) (hk : 0 < k)
    (hu : 16*(k:ℝ)*(n+a) ≤ (n:ℝ)^2) : test k (slack (n:=n) a) ≤ -1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < 2*(k:ℝ)-1 := by linarith
  unfold slack
  rw [test_add,test_sub,test_const hk,test_const hk]
  apply le_of_mul_le_mul_left _ ht
  have hpar : 0 ≤ (2*(k:ℝ)-1) * ↑(n%2) := mul_nonneg ht.le (Nat.cast_nonneg _)
  have he := test_quadratic (n:=n) hk
  nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) ha]

lemma LP.exp_bound (P : LP n a m) (H : Arbitrary.ConicalTable G C c)
    (hn : 3 ≤ n) (ha : 0 ≤ a) (hk : 0 < k)
    (hu : 16*(k:ℝ)*(n+a) ≤ (n:ℝ)^2) :
    1 ≤ C * Real.exp (-c * (2*k)) * (((m:ℝ)+1) * (5*(n:ℝ)^2)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ha' : a ≤ (n:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hk' ha]
  obtain ⟨q,hq,he⟩ := P.approx H hk ha'
  refine le_trans ?_ ((test_bound k _).trans he)
  rw [test_sub]
  exact le_trans (by linarith [test_slack hn ha hk hu,test_positive hk hq])
    (neg_le_abs _)


lemma LP.log_bound (P : LP n a m) (H : Arbitrary.ConicalTable G C c) (hC : 0 < C)
    (hn : 3 ≤ n) (ha : 0 ≤ a) (hu : 16*(k:ℝ)*(n+a) ≤ (n:ℝ)^2) :
    2*c*k ≤ |Real.log (5*C)| + 3*Real.log ((m:ℝ)+1) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast P.linear hn
  have hlog := Real.log_le_log hn0 (show (n:ℝ) ≤ (m:ℝ)+1 by linarith)
  by_cases hk : 0 < k
  · have he := P.exp_bound H hn ha hk hu
    rw [show C * Real.exp (-c * (2*k)) * (((m:ℝ)+1) * (5*(n:ℝ)^2)) =
        (5*C) * Real.exp (-c * (2*k)) * ((m:ℝ)+1) * (n:ℝ)^2 by ring] at he
    have hl := Real.log_le_log zero_lt_one he
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow] at hl
    norm_num at hl
    linarith [le_abs_self (Real.log (5*C))]
  · rw [show k = 0 by omega, Nat.cast_zero,mul_zero]
    exact add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by simp)))

theorem lower : ∃ b : ℝ, 0 < b ∧ ∀ {n : ℕ} {a : ℝ} {m : ℕ},
    3 ≤ n → 0 ≤ a → LP n a m →
    b * (Real.log n + u n a) ≤ Real.log ((m:ℝ)+1) := by
  obtain ⟨C,c,hC,hc,H⟩ := recovered
  let R := 8 * |Real.log (5*C)| + 16*c
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR : 0 < R := by unfold R; positivity
  have hD : 0 < 24 + c + R/Real.log 2 := by positivity
  refine ⟨c / (24 + c + R/Real.log 2),by positivity,?_⟩
  intro n a m hn ha P
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast P.linear hn
  have hlog := Real.log_le_log hn0 (show (n:ℝ) ≤ (m:ℝ)+1 by linarith)
  have hlarge := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ (m:ℝ)+1 by linarith)
  have hcost : R ≤ (R/Real.log 2) * Real.log ((m:ℝ)+1) := by
    calc
      _ = (R/Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ h2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (by positivity)
  let k := ⌊u n a / 16⌋₊
  have hk : (k:ℝ) ≤ u n a / 16 := Nat.floor_le (by unfold u; positivity)
  have hku : 16*(k:ℝ) * (n+a) ≤ (n:ℝ)^2 :=
    (le_div_iff₀ (by positivity : 0 < (n:ℝ)+a)).mp (show 16*(k:ℝ) ≤ u n a by linarith)
  have he := P.log_bound H hC hn ha hku
  have hu : u n a / 16 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  unfold R at *
  linarith [mul_le_mul_of_nonneg_left hlog hc.le, mul_lt_mul_of_pos_left hu hc]

end CliqueLP
