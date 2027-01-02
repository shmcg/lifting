module

public import Lifting.Balanced.Smooth.SwitchGram
public import Lifting.Balanced.Smooth.Tower

@[expose] public section

/-! # Two consecutive global switch cuts at arbitrary width -/

noncomputable section
namespace SmoothLift.Switch
set_option linter.concreteInstances false
variable [sys : System]
open Matrix Real Finset FinalDegree Tensor Local Gadget Unconditional
open scoped MatrixOrder

variable {n : ℕ} {m r : Type} [Fintype m] [Fintype r]

def stage (p : ℝ) (f : I → ℝ) (j : Option I) (z : I) :=
  ∑ x, op p z j x * f x

lemma step_zero (p : ℝ) (f : I → ℝ) : stage p f none = K p f := by
  funext z
  simp only [stage, op, weight, row, Real.sqrt_one, one_mul, kernelAll_eval]

lemma step_x (p : ℝ) (f : I → ℝ) (j : I) (x : X) :
    stage p f (some j) (.inl x) = 0 := by
  by_cases h : j = .inl x
  · subst j
    simp [stage, op, weight, row, kernelAll]
  · simp [stage, op, weight, kernelAll, h]

lemma step_y (p : ℝ) (f : I → ℝ) (j : I) (y : Y) :
    stage p f (some j) (.inr y) = √(kernel p y j) * (f j - K p f (.inr y)) := by
  simp only [stage, op, weight, row, mul_assoc, ← Finset.mul_sum, sub_mul,
    Finset.sum_sub_distrib, kernelAll_eval]
  simp [kernelAll]

lemma flag_y {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (f : I → ℝ) (y : Y) :
    (∑ j, (stage p f (some j) (.inr y))^2) =
       varMix p (channel (fx f) y) (fiberVar (fx f) y) (fy f y) := by
  rw [← kernel_var]
  apply Finset.sum_congr rfl
  intro j _
  rw [step_y, mul_pow, Real.sq_sqrt (show 0 ≤ kernel p y j from k_nn hp hp' (.inr y) j)]

def doubleOp (p q : ℝ) (z : I) (r : Option I × Option I) (x : I) :=
  ∑ v, op q z r.2 v * op p v r.1 x

lemma double_eval (p q : ℝ) (f : I → ℝ) (z : I) (r : Option I × Option I) :
    (∑ x, doubleOp p q z r x * f x) = stage q (stage p f r.1) r.2 z := by
  simp only [doubleOp, stage, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma stage_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (f : I → ℝ) (y : Y) (t : ℝ) :
    ∑ j, exp (t * flag j) * (stage q f j (.inr y))^2 =
      (mean q (channel (fx f) y) (fy f y))^2 +
      exp t * varMix q (channel (fx f) y) (fiberVar (fx f) y) (fy f y) := by
  rw [Fintype.sum_option, ← flag_y hq hq']
  simp only [step_zero, flag, mul_zero, exp_zero, one_mul, mul_one, Finset.mul_sum]
  rfl

lemma double_energy {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (f : I → ℝ) (y : Y) (s t : ℝ) :
    (∑ j : Option I × Option I, exp (-s * flag j.1 + t * flag j.2) *
      (∑ x, doubleOp p q (.inr y) j x * f x)^2) =
    weighted p q (channel (fx f) y) (fiberVar (fx f) y) (fy f y) s t := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Real.exp_add, double_eval, mul_assoc, ← Finset.mul_sum, stage_bound hq hq',
    step_zero]
  simp only [flag, mul_one, mul_zero, exp_zero, one_mul]
  have h (j : I) : fx (stage p f (some j)) = fun _ => 0 := funext (step_x p f j)
  have hz : fiberVar (fun _ => 0) y = 0 := by simp [fiberVar, channel]
  have hz' : channel (fun _ => 0) y = 0 := by simp [channel]
  have hK : fx (K p f) = fx f := rfl
  simp only [h, hz, hz', hK, fy, K, weighted]
  congr 1
  have hf := flag_y hp hp' f y
  unfold fy at hf
  rw [← hf]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold mean varMix; ring

lemma local_switch {a b c h ε u : ℝ} (ha : 1/4 ≤ a) (hab : a < b) (hbc : b < c)
    (hh : 0 < h) (hh' : h ≤ b-a) (hu : u = (c-b)*(1/h+4))
    (he : 0 < ε) (he' : ε ≤ 1/8) (f : I → ℝ) (z : I) :
    (∑ j : Option I × Option I, (1 * exp (-tilt₁ ε u * flag j.1 + tilt₂ ε u * flag j.2)) *
      (∑ x, doubleOp (a/b) (b/c) z j x * f x)^2) ≤
    ∑ x, kernelAll (a/c) z x * (f x)^2 := by
  have ha0 : 0 < a := by linarith
  have hb := ha0.trans hab
  have hc := hb.trans hbc
  have hu0 : 0 < u := hu.symm ▸ mul_pos (sub_pos.mpr hbc) (by positivity)
  cases z with
  | inl x =>
    simp only [Fintype.sum_prod_type, Fintype.sum_option, double_eval, step_x,
      step_zero, flag, K, fx, kernelAll]
    simp
  | inr y =>
    simp only [one_mul]
    rw [double_energy (div_pos ha0 hb).le ((div_le_one hb).mpr hab.le)
      (div_pos hb hc).le ((div_le_one hc).mpr hbc.le), kernelAll, kernel_square,
      show a/c = (b/c)*(a/b) by field_simp]
    exact Local.conditional (div_pos ha0 hb).le ((div_lt_one hb).mpr hab)
      (div_pos hb hc) ((div_le_one hc).mpr hbc.le) (fiberVar_nn _ _)
      he he' hu0 (hu.symm ▸ Local.ratio_cost ha hab hbc hh hh')

abbrev Pair (n : ℕ) := Fin n → Option I × Option I

def doubleAll (a b c : ℝ) (z : W n) (j : Pair n) (x : W n) :=
  ∏ i, doubleOp (a/b) (b/c) (z i) (j i) (x i)

def keep (n : ℕ) (L L' : ℝ) :=
  univ.filter fun j : Pair n => (∑ i, flag (j i).1) ≤ L ∧ ¬ (∑ i, flag (j i).2) ≤ L'

theorem combined {a b c h ε u L L' P : ℝ}
    (ha : 1/4 ≤ a) (hab : a < b) (hbc : b < c)
    (hh : 0 < h) (hh' : h ≤ b-a) (hu : u = (c-b)*(1/h+4))
    (he : 0 < ε) (he' : ε ≤ 1/8) (hP : 0 ≤ P) (hL : L ≤ P) (hL' : (1+8*ε)*u*P ≤ L')
    (F : W n → Matrix m r ℝ) (z : W n) :
    (∑ j ∈ keep n L L', (Transfer.frame (doubleAll a b c z) F j)ᴴ *
      Transfer.frame (doubleAll a b c z) F j) ≤
      exp (-(ε^2)*P*min 1 u) • Kmat a c (gram F) z := by
  have ha0 : 0 < a := by linarith
  have hc := (ha0.trans hab).trans hbc
  have hu0 : 0 < u := hu.symm ▸ mul_pos (sub_pos.mpr hbc) (by positivity)
  have hc0 := k_nn (div_pos ha0 hc).le ((div_le_one hc).mpr (hab.trans hbc).le)
  obtain ⟨hs, _, ht, _⟩ := tilt_bounds he hu0
  have ht' : ∀ j ∈ keep n L L', total (fun _ j => flag j.1) j ≤ L ∧
      L' ≤ total (fun _ j => flag j.2) j := by
    intro j hj
    obtain ⟨hl,hd⟩ := (mem_filter.mp hj).2
    exact ⟨hl, (not_le.mp hd).le⟩
  have hres := Transfer.gram_transfer (doubleAll a b c z)
    (mass (fun i => kernelAll (a/c) (z i))) (fun _ => 1) (keep n L L')
    (exp (-(ε^2)*P*min 1 u)) (fun f => by
      have h1 := two_counter (n:=n) (X:=I) (Y:=Option I × Option I)
        (fun i => kernelAll (a/c) (z i)) (fun _ _ => 1)
        (fun _ j => flag j.1) (fun _ j => flag j.2)
        (fun i => doubleOp (a/b) (b/c) (z i))
        (fun i => hc0 (z i)) (fun _ _ => zero_le_one) hs.le ht.le
        (fun i g => local_switch ha hab hbc hh hh' hu he he' g (z i))
        (keep n L L') ht' f
      simp only [mass, prod_const_one, one_mul] at h1
      simp only [one_mul]
      exact le_trans h1 (mul_le_mul_of_nonneg_right (tilt_cutoff he he' hu0 hP hL hL')
        (sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun i _ => hc0 (z i) (x i)) (sq_nonneg _)))) F
  simpa only [one_smul] using! hres

lemma doubleAll_eq (a b c : ℝ) (z : W n) (j k : R n) (x : W n) :
    doubleAll a b c z (fun i => (j i, k i)) x =
      ∑ v, opAll b c z k v * opAll a b v j x := by
  unfold doubleAll doubleOp
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib, opAll]

omit [Fintype m] [Fintype r] in
lemma stacked_entry {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (c L : ℝ) (F : W n → Matrix m r ℝ) (z : W n) (j k : R n) (v : m) (i : r) :
    piece b c (cut a b L F) z k (j,v) i =
      if count j ≤ L then (Transfer.frame (doubleAll a b c z) F (fun t => (j t, k t))) v i
      else 0 := by
  simp only [piece, Transfer.frame, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, cut_eq ha hab hb, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero]
  split
  · simp only [
      doubleAll_eq, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  · rfl

omit [Fintype r] in
lemma combine_rows {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (L L' : ℝ) (F : W n → Matrix m r ℝ) (z : W n) :
    tail b c L' (cut a b L F) z =
      ∑ j ∈ keep n L L', (Transfer.frame (doubleAll a b c z) F j)ᴴ *
        Transfer.frame (doubleAll a b c z) F j := by
  have hb := ha.trans_lt hab
  rw [tail_eq hb.le hbc.le (hb.trans hbc)]
  let E := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Option I) (fun _ => Option I)
  unfold keep
  rw [sum_filter, sum_filter, ← E.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk' (j : R n) : E.symm (j,k) = (fun i => (j i, k i)) := rfl
  simp only [hk']
  by_cases hk : count k ≤ L'
  · have hx : (∑ i, flag (k i)) ≤ L' := hk
    simp [hx, hk]
  · rw [ite_eq_left hk]
    ext i l
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (if count j ≤ L ∧ ¬ count k ≤ L' then _ else (0 : Matrix r r ℝ)) i l
    by_cases hj : count j ≤ L <;>
      simp only [Matrix.conjTranspose_apply, stacked_entry ha hab.le hb, hk, hj,
        ite_true, ite_false, not_false_eq_true, and_self, false_and, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, Matrix.mul_apply]

theorem transfer {a b c h ε u L L' P : ℝ}
    (ha : 1/4 ≤ a) (hab : a < b) (hbc : b < c)
    (hh : 0 < h) (hh' : h ≤ b-a) (hu : u = (c-b)*(1/h+4))
    (he : 0 < ε) (he' : ε ≤ 1/8) (hP : 0 ≤ P) (hL : L ≤ P) (hL' : (1+8*ε)*u*P ≤ L')
    (F : W n → Matrix m r ℝ) (z : W n) :
    tail b c L' (cut a b L F) z ≤
      exp (-(ε^2)*P*min 1 u) • Kmat b c (Kmat a b (gram F)) z := by
  have ha0 : 0 ≤ a := by linarith
  rw [combine_rows ha0 hab hbc, tower_Kmat _ _ _ (ha0.trans_lt hab)]
  exact combined ha hab hbc hh hh' hu he he' hP hL hL' F z

end SmoothLift.Switch
