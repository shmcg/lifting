import Lifting.Analytic.SlackPositive

/-! The middle-layer functional has dual Fourier norm at most one on the
space of degree at most 2d. Split each character into two shorter ones and
apply positivity to the squares of their sum and difference. -/
noncomputable section
namespace OddMid
open Finset Balanced Balanced.Swap
open scoped BigOperators Classical
variable {n d : ℕ} {f : Word n → ℝ}

lemma degree_vanish (hf : DegreeLT d f) (s : Mask n) (hs : d ≤ s.card) :
    fourier f s = 0 := by
  induction hf with
  | zero => simp [fourier]
  | depends t ht f hf =>
    obtain ⟨i,hi,hj⟩ : ∃ i ∈ s, i ∉ t := by
      by_contra! e
      exact (not_lt_of_ge hs) ((card_le_card (show s ⊆ t from fun _ h => e _ h)).trans_lt ht)
    let w : Word n := fun j => if j = i then true else false
    have he : (fun z => f (shift z w)) = f := by
      funext z
      refine hf _ _ fun a ha => ?_
      have hai : a ≠ i := by rintro rfl; contradiction
      simp [shift,w,hai]
    have hw : chi s w = -1 := by
      unfold chi
      rw [prod_eq_single_of_mem i hi]
      · simp [w,sgn]
      · intro j _ hj; simp [w,hj,sgn]
    have e := fourier_shift f s w
    rw [he,hw] at e
    linarith
  | add _ _ ih ig =>
    simp only [fourier,add_mul,expect_add_distrib] at *
    rw [ih,ig,add_zero]
  | smul a _ ih =>
    simp only [fourier,mul_assoc,← mul_expect] at *
    rw [ih,mul_zero]

lemma chi_deg (s : Mask n) (hs : s.card ≤ d) : DegreeLT (d+1) (chi s) :=
  .depends s (by omega) _ (fun x y h => prod_congr rfl (fun j hj => congrArg sgn (h j hj)))

lemma chi_square (s : Mask n) (z : Word n) : chi s z ^ 2 = 1 := by
  unfold chi
  rw [← prod_pow]
  apply prod_eq_one
  intro i _
  cases h : z i <;> norm_num [sgn]

lemma eval_chi (hn : 4*d ≤ n) (s : Mask n) (hs : s.card ≤ 2*d) :
    |eval (chi s)| ≤ 1 := by
  obtain ⟨t,ht,hc⟩ := exists_subset_card_eq (min_le_left s.card d)
  have hu := card_sdiff_of_subset ht
  have ht1 := chi_deg (d:=d) t (by omega)
  have ht2 := chi_deg (d:=d) (s \ t) (by omega)
  have h (a : ℝ) (ha : a^2 = 1) : 0 ≤ 2 + (2*a) * eval (chi s) := by
    have hpos := eval_square_nonneg hn (ht2.add (ht1.smul a))
    have e (z : Word n) :
        (chi (s \ t) z + a * chi t z)^2 = 2 + (2*a) * chi s z := by
      have he : chi (s \ t) z * chi t z = chi s z := prod_sdiff ht
      rw [add_sq,mul_pow,chi_square,chi_square,ha,← he]
      ring
    simp only [e,eval_add,eval_scale,eval_const] at hpos
    exact hpos
  exact abs_le.mpr ⟨by linarith [h 1 (by norm_num)],by linarith [h (-1) (by norm_num)]⟩

lemma eval_bound (hn : 4*d ≤ n) (hf : DegreeLT (d+d) f) :
    |eval f| ≤ ∑ s, |fourier f s| := by
  have he : eval f = ∑ s, fourier f s * eval (chi s) := by
    rw [← show eval (fun z => ∑ s, fourier f s * chi s z) = eval f by simp only [inversion]]
    rw [eval_sum univ (fun s z => fourier f s * chi s z)]
    simp only [eval_scale]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s.card ≤ 2*d
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (eval_chi hn s hs)
  · simp [degree_vanish hf s (by omega)]

lemma signs_degree (hd : 2 ≤ d) : DegreeLT d (signs (n:=n)) := by
  refine sum_closed (DegreeLT (α:=Bool) (i:=Fin n) d) .zero (fun _ _ => DegreeLT.add) univ
    (fun i z => sgn (z i)) fun i => ?_
  exact .depends {i} (by simp; omega) _ (fun x y h => congrArg sgn (h i (by simp)))

lemma sos_degree (hq : SOS d f) : DegreeLT (d+d) f := by
  induction hq with
  | zero => exact .zero
  | square h => simp only [sq]; exact h.mul h
  | add _ _ ih ig => exact .add ih ig
  | scale _ _ ih => exact .smul _ ih

/-- Dual certificate for the odd knapsack lower bound at arbitrary shift. -/
theorem gap (hn : 4*d ≤ n) (hd : 2 ≤ d) (hq : SOS d f) (a : ℝ) :
    a ≤ ∑ s, |fourier (fun z => (signs z ^ 2 - a) - f z) s| := by
  have hd' : DegreeLT (d+d) (fun z : Word n => (signs z ^ 2 - a) - f z) := by
    have hs := signs_degree (n:=n) hd
    have ha : DegreeLT (d+d) (fun _ : Word n => -a) :=
      .depends ∅ (by simp; omega) _ (fun _ _ _ => rfl)
    simpa only [sq,neg_one_mul,sub_eq_add_neg] using
      ((hs.mul hs).add ha).add ((sos_degree hq).smul (-1))
  have hpos : 0 ≤ eval f := by
    cases d with
    | zero => omega
    | succ k => exact eval_pos (by omega) hq
  refine le_trans ?_ (eval_bound hn hd')
  rw [eval_sub, eval_sub, eval_square (by omega),eval_const]
  linarith [neg_le_abs (0 - a - eval f)]

end OddMid
