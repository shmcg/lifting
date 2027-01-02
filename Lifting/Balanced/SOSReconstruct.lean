module

public import Lifting.Balanced.Smooth.Radius
public import Lifting.Balanced.Smooth.Switch
public import Lifting.Balanced.Smooth.FinalDegree
public import Lifting.Balanced.Smooth.Projection

@[expose] public section

/-! ## Synthesis after the final cut
The local degree transform pads the value of every unflagged channel
with its mean. Synthesis subtracts any spurious constant in the centered
part. That makes synthesis contractive even on truncated coefficients.

-/



noncomputable section
namespace SmoothLift.Reconstruct
set_option linter.concreteInstances false
variable [sys : System]
open Finset Real Tensor FinalDegree Unconditional Projection
open scoped MatrixOrder

def syn (a b : ℝ) : I × Option I → Row → ℝ
  | (_, none), none => 1
  | (z, none), some (.inl w) => (if w=z then 1 else 0) - law b w
  | (.inr y, some i), some (.inr (w,j)) =>
    if (w,j) = (y,i) then √(kernel (a/b) y i) else 0
  | _, _ => 0

lemma syn_mean (a b : ℝ) (z : I) (g : Row → ℝ) :
    ∑ r, syn a b (z, none) r * g r =
    g none + (g (some (.inl z)) - avg (law b) (fun w => g (some (.inl w)))) := by
  cases z <;> rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type] <;>
    simp only [syn, one_mul, sub_mul, ite_mul, zero_mul, Finset.sum_const_zero, add_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, avg]

lemma syn_x (a b : ℝ) (x : X) (i : I) (g : Row → ℝ) :
    ∑ r, syn a b (.inl x, some i) r * g r = 0 := by
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [syn]

lemma syn_y (a b : ℝ) (y : Y) (i : I) (g : Row → ℝ) :
    ∑ r, syn a b (.inr y, some i) r * g r =
      √(kernel (a/b) y i) * g (some (.inr (y,i))) := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp only [syn, zero_mul, sum_const_zero, zero_add]
  change ∑ p : Y × I, (if p = (y,i) then √(kernel (a/b) y i) else 0) *
    g (some (.inr p)) = _
  simp

lemma shifted (b m : ℝ) (f : I → ℝ) :
    ∑ z, law b z * (m + (f z - avg (law b) f))^2 =
      m^2 + (∑ z, law b z * f z ^ 2) - avg (law b) f ^2 := by
  let u := avg (law b) f
  have e : ∑ z, law b z * (m + (f z - u))^2 =
      ∑ z, (law b z * (m - u)^2 + (2*(m-u)) * (law b z * f z) + law b z * f z^2) :=
    sum_congr rfl fun _ _ => by ring
  rw [e, sum_add_distrib, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, law_one]
  dsimp [u, avg]
  ring

lemma syn_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) (g : Row → ℝ) :
    ∑ z : I × Option I, law b z.1 * (∑ r, syn a b z r * g r)^2 ≤
    ∑ r, wt a b r * g r^2 := by
  have h : ∀ y i, 0 ≤ kernel (a/b) y i := by
    have hb := ha.trans hab
    have : 0 ≤ 1-a/b := sub_nonneg.mpr ((div_le_one hb).mpr hab.le)
    intro y i
    cases i with
    | inl x => exact mul_nonneg this (sys.knn y x)
    | inr y => simp only [kernel]; split <;> positivity
  have e : (∑ z : I, ∑ i : I, law b z * (∑ r, syn a b (z,some i) r * g r)^2) =
      ∑ z : Y × I, wt a b (some (.inr z)) * (g (some (.inr z)))^2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type (fun z : Y × I => wt a b (some (.inr z)) * (g (some (.inr z)))^2)]
    simp only [syn_x, syn_y, sq, mul_zero, Finset.sum_const_zero, zero_add]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro i _
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (h _ _)]
    simp only [law,wt,mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_option (fun r : Row => wt a b r * g r^2),
      Fintype.sum_sum_type (fun q : I ⊕ (Y × I) => wt a b (some q) * g (some q)^2)]
  simp only [Fintype.sum_option (α:=I), syn_mean, sum_add_distrib]
  rw [e, shifted b (g none) (fun z => g (some (.inl z)))]
  simp only [wt, one_mul]
  linarith [sq_nonneg (avg (law b) (fun z => g (some (.inl z))))]

open Switch

lemma mean_center {a b : ℝ} (hb : 0 < b) (x : I) :
    avg (law b) (fun w => mat a b (some (.inl w)) x) = 0 := by
  let f := fun i : I => if i=x then (1 : ℝ) else 0
  have h1 (z : I) : K (a/b) f z = kernelAll (a/b) z x := by
    rw [← kernelAll_eval]
    simp only [f, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : avg (law a) f = law a x := by
    simp only [avg, f, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 := tower a b hb f
  rw [h2, show K (a/b) f = fun z => kernelAll (a/b) z x from funext h1] at h3
  simp only [avg, mat, mul_sub, sum_sub_distrib] at h3 ⊢
  rw [← Finset.sum_mul, law_one, one_mul, h3, sub_self]

lemma local_synth {a b : ℝ} (hb : 0 < b) (z : I) (j : Option I) (x : I) :
    (∑ r, syn a b (z,j) r * mat a b r x) =
      √(weight (a/b) z j) * row (a/b) z j x := by
  cases j with
  | none =>
    rw [syn_mean _ _ z (fun r => mat a b r x), mean_center hb]
    simp only [mat,weight,row,Real.sqrt_one]
    ring
  | some i =>
    cases z with
    | inl e =>
      rw [syn_x _ _ _ _ (fun r => mat a b r x)]
      by_cases hi : i = .inl e
      · simp [hi, weight, row, kernelAll]
      · simp [weight, kernelAll, hi]
    | inr y =>
      rw [syn_y _ _ _ _ (fun r => mat a b r x)]
      rfl

lemma compat (a b : ℝ) (z : I) (j : Option I) (r : Row)
    (h : syn a b (z,j) r ≠ 0) : first r = flag j := by
  rcases r with _|w|⟨y,i⟩ <;> cases z <;> cases j <;> simp_all [first, flag, syn]

variable {n : ℕ}

abbrev Coef (n : ℕ) := Fin n → Row

def digits (r : Coef n) : ℝ := ∑ i, first (r i)
def level (r : Coef n) : ℝ := ∑ i, degree (r i)
def amp (a b : ℝ) (z : W n) (j : R n) (r : Coef n) :=
  ∏ i, syn a b (z i,j i) (r i)
def val (a b : ℝ) (f : W n → ℝ) := applyWord (fun _ => mat a b) f

lemma compatible (a b : ℝ) (z : W n) (j : R n) (r : Coef n)
    (h : amp a b z j r ≠ 0) : digits r = count j := by
  apply Finset.sum_congr rfl
  intro i hi
  exact compat _ _ _ _ _ (fun hz => h (prod_eq_zero hi hz))

lemma wt_nn' {a b : ℝ} (ha : 0 < a) (hab : a < b) (z : I) (j : Option I) :
    0 ≤ weight (a/b) z j := by
  have hb := ha.trans hab
  have : 0 ≤ 1-a/b := sub_nonneg.mpr ((div_le_one hb).mpr hab.le)
  rcases j with _ | i
  · exact zero_le_one
  cases z with
  | inl x => simp only [weight,kernelAll]; split <;> norm_num
  | inr y =>
    cases i with
    | inl x => exact mul_nonneg this (sys.knn y x)
    | inr y => simp only [weight,kernelAll,kernel]; split <;> positivity

lemma synth {a b : ℝ} (ha : 0 < a) (hab : a < b) (z : W n) (j : R n)
    (f : W n → ℝ) :
    (∑ r, amp a b z j r * val a b f r) =
    √(prob a b z j) * ∑ x, coeff a b z j x * f x := by
  unfold val applyWord
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold amp coeff prob
  simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i r => syn a b (z i, j i) r * mat a b r (x i))]
  simp only [local_synth (a:=a) (ha.trans hab), Finset.prod_mul_distrib]
  have e : (∏ i, √(weight (a/b) (z i) (j i))) = √(∏ i, weight (a/b) (z i) (j i)) := by
    have hn : 0 ≤ ∏ i, weight (a/b) (z i) (j i) :=
      Finset.prod_nonneg (fun _ _ => wt_nn' ha hab _ _)
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt hn, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun _ _ => Real.sq_sqrt (wt_nn' ha hab _ _))
  rw [e]

def liftPair (n : ℕ) : W n × R n ≃ (Fin n → I × Option I) where
  toFun z i := (z.1 i,z.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def μ (a : ℝ) (x : W n) := mass (fun _ => law a) x

lemma muSum (a : ℝ) : ∑ x : W n, μ a x = 1 := by
  unfold μ mass
  rw [← Fintype.prod_sum (fun _ : Fin n => law a)]
  exact Finset.prod_eq_one fun _ _ => law_one a

lemma syn_contraction {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (g : Coef n → ℝ) :
    (∑ z, μ b z * ∑ j, (∑ r, amp a b z j r * g r)^2) ≤
      ∑ r, mass (fun _ => wt a b) r * g r ^2 := by
  have h := product_contraction (n:=n) (fun _ => wt a b)
    (fun _ (w : I × Option I) => law b w.1)
    (fun _ => syn a b) (fun _ => wt_nn ha hab hb)
    (fun _ w => law_nn (ha.trans hab).le hb w.1) (fun _ => syn_bound ha hab) g
  rw [← (liftPair n).sum_comp, Fintype.sum_prod_type] at h
  simp only [Finset.mul_sum]
  exact h

def small (L : ℝ) (d : ℕ) (r : Coef n) : Prop :=
  digits r ≤ L ∧ level r < d
def large (L : ℝ) (d : ℕ) (r : Coef n) : Prop :=
  digits r ≤ L ∧ (d:ℝ) ≤ level r

open scoped Classical

def low (a b L : ℝ) (d : ℕ) (f : W n → ℝ) (z : W n) (j : R n) :=
  ∑ r, amp a b z j r * (if small L d r then val a b f r else 0)
def high (a b L : ℝ) (d : ℕ) (f : W n → ℝ) (z : W n) (j : R n) :=
  ∑ r, amp a b z j r * (if large L d r then val a b f r else 0)
def clip (a b L : ℝ) (f : W n → ℝ) (z : W n) (j : R n) :=
  if count j ≤ L then √(prob a b z j) * ∑ x, coeff a b z j x * f x else 0

lemma split_degree {a b : ℝ} (ha : 0 < a) (hab : a < b) (L : ℝ) (d : ℕ)
    (f : W n → ℝ) (z : W n) (j : R n) :
    clip a b L f z j - low a b L d f z j = high a b L d f z j := by
  unfold clip low high
  rw [← synth ha hab, sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
  by_cases hj : count j ≤ L
  · rw [ite_eq_left hj]
    apply sum_congr rfl
    intro r _
    by_cases h : amp a b z j r = 0
    · simp [h]
    have h' : digits r ≤ L := (compatible _ _ _ _ _ h).trans_le hj
    rcases lt_or_ge (level r) (d:ℝ) with hlt | hge
    · simp [small, large, h', hlt, not_le.mpr hlt]
    · simp [small, large, h', hge, not_lt.mpr hge]
  · rw [ite_eq_right hj]
    symm
    apply sum_eq_zero
    intro r _
    by_cases h : amp a b z j r = 0
    · simp [h]
    simp [small, large, compatible _ _ _ _ _ h, hj]

lemma low_degree {a b L : ℝ} (d : ℕ) (f : W n → ℝ) (j : R n) :
    DegreeLT d (fun z => low a b L d f z j) := by
  unfold low
  suffices ∀ T : Finset (Coef n), DegreeLT d
      (fun z : W n => ∑ r ∈ T, amp a b z j r * (if small L d r then val a b f r else 0)) from
    this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simpa only [sum_empty] using (DegreeLT.zero (i:=Fin n) (α:=I) (d:=d))
  | @insert r s hrs ih =>
    simp only [Finset.sum_insert hrs]
    refine DegreeLT.add ?_ ih
    by_cases h : small L d r
    · let S := univ.filter (fun i => r i ≠ none)
      have hc : (S.card : ℝ) = level r := by
        unfold level
        calc
          _ = ∑ i ∈ S, (1 : ℝ) := by simp
          _ = _ := by
            unfold S
            rw [sum_filter]
            exact sum_congr rfl fun i _ => by cases hi : r i <;> simp [degree]
      have hs : S.card < d := by exact_mod_cast hc.trans_lt h.2
      apply DegreeLT.depends S hs
      intro x y he
      apply congrArg (fun t => t * (if small L d r then val a b f r else 0))
      refine prod_congr rfl fun i _ => ?_
      by_cases h0 : r i = none
      · cases h1 : j i <;> cases hx : x i <;> cases hy : y i <;> simp [h0, syn]
      rw [he i (by simp [S,h0])]
    · simp only [ite_eq_right h, mul_zero]
      exact DegreeLT.zero

lemma high_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (L : ℝ) (d : ℕ) (f : W n → ℝ) :
    (∑ z, μ b z * ∑ j, (clip a b L f z j - low a b L d f z j)^2) ≤
      exp (L - rate a b * d) * ∑ x, μ a x * f x ^2 := by
  simp only [split_degree ha hab L d f]
  let g := fun r : Coef n => if large L d r then val a b f r else 0
  refine le_trans (syn_contraction ha hab hb g) ?_
  have ht := degree_tail (L:=L) (d:=d) ha hab hb (univ.filter (large L d))
    (fun r hr => (mem_filter.mp hr).2) f
  rw [sum_filter] at ht
  apply le_trans _ ht
  apply sum_le_sum
  intro r _
  by_cases h : large L d r <;> simp [g,h,val]

variable {m ι : Type} [Fintype m] [Fintype ι]

def lower (a b L : ℝ) (d : ℕ) (V : W n → Matrix m ι ℝ) (z : W n) :
    Matrix (R n × m) ι ℝ :=
  Matrix.of fun j k => low a b L d (fun x => V x j.2 k) z j.1

lemma matrix_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (L : ℝ) (d : ℕ) (V : W n → Matrix m ι ℝ) :
    (∑ z, μ b z * frobSq (cut a b L V z - lower a b L d V z))
      ≤ exp (L - rate a b * d) * ∑ x, μ a x * frobSq (V x) := by
  have h0 (z : W n) :
      frobSq (cut a b L V z - lower a b L d V z) =
      ∑ i, ∑ k, ∑ j, (clip a b L (fun x => V x i k) z j -
        low a b L d (fun x => V x i k) z j)^2 := by
    unfold frobSq
    rw [Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  simp_rw [h0]
  simp only [frobSq, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s:=univ) (t:=univ) (f:=fun (x : W n) (i : m) =>
      ∑ k, exp (L - rate a b * d) * (μ a x * (V x i k)^2))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun (x : W n) (k : ι) =>
      exp (L - rate a b * d) * (μ a x * (V x i k)^2))]
  refine Finset.sum_le_sum fun k _ => ?_
  simpa only [Finset.mul_sum] using high_bound ha hab hb L d (fun x => V x i k)

end SmoothLift.Reconstruct
