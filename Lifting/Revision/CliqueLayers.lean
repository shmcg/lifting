import Lifting.Analytic.SlackBound

/-! Express the middle-layer functional on a bounded-degree space by signed
averages over integral layers. We first symmetrize a word by permuting
its coordinates. A moment recurrence then avoids polynomial basis changes. -/
noncomputable section
namespace OddMid
open Finset Balanced Balanced.Swap
open scoped BigOperators Classical

variable {n d : ℕ}
def layer (z : Word n) (f : Word n → ℝ) := 𝔼 p : Equiv.Perm (Fin n), f (z ∘ p)

lemma mono_exchange (z : Word n) (s : Mask n) (i j : Fin n)
    (hi : i ∉ s) (hj : j ∉ s) :
    layer z (mono (insert i s)) = layer z (mono (insert j s)) := by
  unfold layer
  simp only [Finset.expect]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ (fun p => ?_)
  rw [mono,prod_insert hi,mono,prod_insert hj]
  simp only [Function.comp_apply, Equiv.coe_mulRight, Equiv.Perm.mul_apply,
    Equiv.swap_apply_right]
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [Equiv.swap_apply_of_ne_of_ne (show k ≠ i from fun e => hi (e ▸ hk)) (show k ≠ j from fun e => hj (e ▸ hk))]

lemma mono_layer (z : Word n) (s : Mask n) :
    layer z (mono s) = mom n (∑ i, bit (z i)) s.card := by
  induction s using Finset.induction_on with
  | empty => simp [layer,mono,mom]
  | @insert i s hi ih =>
    let k := ∑ i, bit (z i)
    have hsum (p : Equiv.Perm (Fin n)) :
        ∑ j, mono (insert j s) (z ∘ p) = k * mono s (z ∘ p) := by
      have he : k = ∑ j, bit ((z ∘ p) j) := (Equiv.sum_comp p (fun j => bit (z j))).symm
      rw [he,sum_mul]
      refine sum_congr rfl (fun j _ => ?_)
      rw [← singleton_union, ← mono_mul]
      simp [mono]
    have he : ∑ j, layer z (mono (insert j s)) = k * layer z (mono s) := by
      unfold layer
      rw [← expect_sum_comm, mul_expect]
      exact expect_congr rfl fun p _ => hsum p
    have hs : (s.card:ℝ) < n := by
      have hh := card_le_univ (insert i s)
      rw [card_insert_of_notMem hi,Fintype.card_fin] at hh
      exact_mod_cast (show s.card < n by omega)
    rw [sum_adjoin s (fun t => layer z (mono t)) (layer z (mono (insert i s)))
      (fun j hj => mono_exchange z s j i hj hi),ih] at he
    rw [card_insert_of_notMem hi,mom]
    apply (eq_div_iff (by linarith : (n:ℝ) - s.card ≠ 0)).mpr
    dsimp only [k] at he
    linarith

lemma bit_sum (z : Word n) : (∑ i, bit (z i)) = ((n:ℝ) - signs z) / 2 := by
  have e (i) : sgn (z i) = 1 - 2 * bit (z i) := by cases h : z i <;> norm_num [sgn,bit]
  simp only [signs,e,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  ring

variable {I : Type} [Fintype I]
lemma reproduce_mom (t a : I → ℝ) (T : ℝ)
    (hp : ∀ j : ℕ, j ≤ d → ∑ i, a i * (t i)^j = T * (0:ℝ)^j)
    (hn : d ≤ n) (k j : ℕ) (hk : k+j ≤ d) :
    ∑ i, a i * (t i)^j * mom n (((n:ℝ)+t i)/2) k =
      T * (0:ℝ)^j * mom n ((n:ℝ)/2) k := by
  induction k generalizing j with
  | zero => simpa [mom] using hp j (by omega)
  | succ k ih =>
    have hkn : k < n := by omega
    have hkn' : (k:ℝ) < n := by exact_mod_cast hkn
    apply mul_left_cancel₀ (sub_pos.mpr hkn').ne'
    rw [mul_sum, mul_left_comm ((n:ℝ)-k) (T * _), mom_step _ hkn]
    calc
      _ = ((n:ℝ)/2-k) * (∑ i, a i * t i^j * mom n (((n:ℝ)+t i)/2) k) +
          (1/2:ℝ) * ∑ i, a i * t i^(j+1) * mom n (((n:ℝ)+t i)/2) k := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        refine sum_congr rfl (fun i _ => ?_)
        rw [mul_left_comm ((n:ℝ)-k), mom_step _ hkn]
        ring
      _ = _ := by rw [ih j (by omega),ih (j+1) (by omega),pow_succ]; ring

lemma reproduce_layer (t a : I → ℝ) (T : ℝ) (z : I → Word n)
    (hp : ∀ j : ℕ, j ≤ d → ∑ i, a i * (t i)^j = T * (0:ℝ)^j)
    (hz : ∀ i, signs (z i) = - t i) (hn : d ≤ n)
    {f : Word n → ℝ} (hf : Span d f) :
    ∑ i, a i * layer (z i) f = T * eval f := by
  induction hf with
  | zero => simp [layer,eval]
  | atom s hs =>
    simp only [mono_layer,bit_sum,hz,sub_neg_eq_add,eval_mono]
    simpa using reproduce_mom t a T hp hn s.card 0 (by omega)
  | add _ _ ih ig =>
    simp only [layer,expect_add_distrib,mul_add,sum_add_distrib,eval_add] at *
    rw [ih,ig]
  | scale b _ ih =>
    simp only [layer,← mul_expect,mul_left_comm (a _) b, ← mul_sum,eval_scale] at *
    rw [ih]; ring

end OddMid
