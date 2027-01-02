import Lifting.Revision.PartitionCode

/-! Fractional subcube partitions. The LP is given by a finite weighted family.
Repeated labeled sets can simply be merged. A value of one of the loss function
means the answer is invalid. -/
noncomputable section
namespace PartitionGap
open Finset Balanced
open scoped BigOperators
variable {l n d r : ℕ} {ι : Type} [Fintype ι]

/-- The common distributional lower bound. Under each syndrome, the
average mass of set i drops by at most λ times its price. -/
lemma distributed (C : Code n d r) (hd : 0 < d)
    (p : Vec r → Row l) (hp : Function.Surjective p)
    (w β cost : ι → ℝ) (a : ι → Answer l) (f : ι → Word n → ℝ) (e rate : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ rate * cost i)
    (hβ : ∑ i, w i * β i = 1)
    (hdrop : ∀ b i, β i ≤ (𝔼 z, C.rho b z * f i z) + rate * cost i)
    (he : ∀ z, ∑ i, w i * f i z * C.rel p z (a i) ≤ e) :
    err l / 2 ≤ e + rate * (∑ i, w i * cost i) := by
  obtain ⟨t,R,hbad⟩ := bad (fun i => w i * β i) a
  obtain ⟨s,rfl⟩ := hp R
  let b : Code.Syn r := (t,s)
  rw [hβ,mul_one] at hbad
  have hav := expect_le_expect (s := univ)
    fun z _ => mul_le_mul_of_nonneg_left (he z) (C.rho_nn b z)
  simp only [mul_sum,expect_sum_comm,← expect_mul,C.rho_mean hd,one_mul] at hav
  apply hbad.trans
  refine le_trans ?_ (add_le_add_left hav _)
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hh : (𝔼 z, C.rho b z * (w i * f i z * C.rel p z (a i))) =
      w i * (𝔼 z, C.rho b z * f i z) * loss t (p s) (a i) := by
    rw [mul_expect,expect_mul]
    refine expect_congr rfl fun z _ => ?_
    change _ = _ * loss b.1 (p b.2) _
    have h := congrArg (fun q => w i * f i z * q) (C.rho_rel p b z (a i))
    linarith only [h]
  rw [hh]
  rcases loss_range t (p s) (a i) with hu|hu
  · simp only [hu,mul_zero,zero_add]
    rw [mul_left_comm]
    exact mul_nonneg (hw i) (hc i)
  · simp only [hu,mul_one]
    rw [mul_left_comm rate,← mul_add]
    exact mul_le_mul_of_nonneg_left (hdrop b i) (hw i)

def box (U : Finset (Fin n)) (a : Word n) (z : Word n) : ℝ :=
  ∏ i ∈ U, if z i = a i then 1 else 0

lemma box_mean (U : Finset (Fin n)) (a : Word n) :
    (𝔼 z, box U a z) = 1/(2:ℝ)^U.card := by
  let f := fun (i : Fin n) (b : Bool) => if i ∈ U then (if b = a i then (1:ℝ) else 0) else 1
  have he (z : Word n) : (∏ i, f i (z i)) = box U a z := by
    simp [f,box]
  have h (i : Fin n) : (𝔼 b : Bool, f i b) = if i ∈ U then (1:ℝ)/2 else 1 := by
    by_cases hi : i ∈ U
    · rw [Fintype.expect_eq_sum_div_card]; simp [f,hi]
    · simp [f,hi]
  have h' := Signed.tensorMean f
  simp_rw [he,h] at h'
  simpa [← prod_filter,div_pow] using h'

lemma box_drop (C : Code n d r) (b : Code.Syn r) (U : Finset (Fin n)) (a : Word n) :
    (𝔼 z, box U a z) ≤ (𝔼 z, C.rho b z * box U a z) + 1/(4:ℝ)^d * 2^U.card := by
  by_cases h : U.card < d
  · rw [C.narrow U h]
    · exact le_add_of_nonneg_right (by positivity)
    · intro z z' hh; exact prod_congr rfl (fun i hi => by rw [hh i hi])
  have hn : 0 ≤ (𝔼 z, C.rho b z * box U a z) := by
    exact expect_nonneg fun z _ => mul_nonneg (C.rho_nn _ _)
      (prod_nonneg fun i _ => by split <;> norm_num)
  apply le_add_of_nonneg_of_le hn
  rw [box_mean,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← mul_pow]
  norm_num
  exact pow_le_pow_right₀ (by norm_num) (by omega)

structure Query (R : Word n → Answer l → ℝ) (e : ℝ) (ι : Type) [Fintype ι] where
  w : ι → ℝ
  U : ι → Finset (Fin n)
  z : ι → Word n
  a : ι → Answer l
  nn : ∀ i, 0 ≤ w i
  unit : ∀ x, ∑ i, w i * box (U i) (z i) x = 1
  bound : ∀ x, ∑ i, w i * box (U i) (z i) x * R x (a i) ≤ e

def Query.cost {R : Word n → Answer l → ℝ} {e : ℝ} (Q : Query R e ι) : ℝ :=
  ∑ i, Q.w i * 2^(Q.U i).card

def δ (d : ℕ) := 1/(48 * (4:ℝ)^d)

lemma query_lower (C : Code n d r) (hd : 0 < d)
    (p : Vec r → Row d) (hp : Function.Surjective p)
    (Q : Query (C.rel p) (1/3 + δ d) ι) :
    (2:ℝ)^d / 48 ≤ Q.cost := by
  have h := distributed C hd p hp Q.w (fun i => 𝔼 z, box (Q.U i) (Q.z i) z)
    (fun i => 2^(Q.U i).card) Q.a (fun i => box (Q.U i) (Q.z i))
    (1/3 + δ d) (1/4^d) Q.nn (by intros; positivity)
    (by simp only [mul_expect, ← expect_sum_comm,Q.unit,Fintype.expect_const])
    (fun b i => box_drop C b _ _) Q.bound
  change err d / 2 ≤ 1/3 + δ d + 1/4^d * Q.cost at h
  have hd1 : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have he : 1/(24*(2:ℝ)^d) ≤ 1/(6*m d) := by
    apply one_div_le_one_div_of_le (mul_pos (by norm_num) (m_pos _))
    unfold m; linarith
  have hh : δ d ≤ 1/(48*(2:ℝ)^d) := by
    unfold δ
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
  rw [err_gap] at h
  have hh' : 1/(48*(2:ℝ)^d) ≤ 1/(4:ℝ)^d * Q.cost := by
    have hx : 1/(24*(2:ℝ)^d) = 2 * (1/(48*(2:ℝ)^d)) := by field_simp; ring
    linarith
  rw [show (4:ℝ)^d = 2^d * 2^d by rw [← mul_pow]; norm_num] at hh'
  field_simp at hh' ⊢
  linarith

lemma predict_bound (l : ℕ) (q : ℝ) (hq : 1/(2*2^l) ≤ q) :
    (1-q) / 2 * err l ≤ 1/3 := by
  apply le_trans (b := (1-1/(2*2^l))/2 * err l)
  · exact mul_le_mul_of_nonneg_right (by linarith) (err_pos l).le
  unfold err
  have := m_pos l
  field_simp
  unfold m
  nlinarith [show (0:ℝ) < 2^l by positivity]

abbrev Assign (U : Finset (Fin n)) := ↥U → Bool
def restrict (U : Finset (Fin n)) (x : Word n) : Assign U := fun i => x i.val
def extend (U : Finset (Fin n)) (a : Assign U) : Word n :=
  fun i => if h : i ∈ U then a ⟨i,h⟩ else false

lemma box_extend (U : Finset (Fin n)) (a : Assign U) (x : Word n) :
    box U (extend U a) x = if a = restrict U x then 1 else 0 := by
  by_cases h : a = restrict U x
  · subst a
    rw [ite_eq_left rfl]
    exact prod_eq_one fun i hi => by simp [extend,hi,restrict]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero i.property (by simp [extend,i.property]; exact Ne.symm hi)

lemma t_extend (C : Code n d r) (x : Word n) :
    C.t (extend C.S (restrict C.S x)) = C.t x := by
  have hh : chi C.S (extend C.S (restrict C.S x)) = chi C.S x := by
    exact prod_congr rfl fun i hi => by simp [extend,hi,restrict]
  simp only [Code.t,hh]

theorem query_upper (C : Code n d r) (p : Vec r → Row (2*d)) :
    ∃ Q : Query (C.rel p) (1/3) (Answer (2*d) ⊕ Assign C.S), Q.cost < 2 := by
  let q : ℝ := 1/(2*2^(2*d))
  have qn : 0 < q := by unfold q; positivity
  have ql : q ≤ 1 := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) ?_ |>.trans_eq (div_one _)
    linarith [one_le_pow₀ (n := 2*d) (by norm_num : (1:ℝ) ≤ 2)]
  let w : Answer (2*d) ⊕ Assign C.S → ℝ :=
    Sum.elim (fun u => (1-q)/2 * dist u.2) (fun _ => q)
  let U : Answer (2*d) ⊕ Assign C.S → Finset (Fin n) := Sum.elim (fun _ => ∅) (fun _ => C.S)
  let z : Answer (2*d) ⊕ Assign C.S → Word n :=
    Sum.elim (fun _ _ => false) (extend C.S)
  let a : Answer (2*d) ⊕ Assign C.S → Answer (2*d) :=
    Sum.elim id (fun o => (C.t (extend C.S o),none))
  have w0 : (∑ u, w (.inl u)) = 1-q := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [w, Sum.elim_inl, ← mul_sum,dist_sum]; ring
  refine ⟨⟨w,U,z,a,?_,?_,?_⟩,?_⟩
  · rintro (u|o)
    · exact mul_nonneg (by linarith) (dist_nn _)
    · exact qn.le
  · intro x
    rw [Fintype.sum_sum_type]
    have h0 (u) : box (U (.inl u)) (z (.inl u)) x = 1 := by simp [U,box]
    have h1 (o) : box (U (.inr o)) (z (.inr o)) x =
        if o = restrict C.S x then 1 else 0 := box_extend _ _ _
    simp only [h0,mul_one,w0,h1,mul_ite,mul_zero,Fintype.sum_ite_eq']
    change 1-q+q = 1
    ring
  · intro x
    rw [Fintype.sum_sum_type]
    have h1 (o) : w (.inr o) * box (U (.inr o)) (z (.inr o)) x *
        C.rel p x (a (.inr o)) = 0 := by
      change q * box C.S (extend C.S o) x * loss (C.t x) _ (C.t (extend C.S o),none) = 0
      rw [box_extend]; split
      · next h => rw [h,t_extend]; simp [loss]
      · ring
    have h0 (b : Bool) :
        (∑ j, w (.inl (b,j)) * box (U (.inl (b,j))) (z (.inl (b,j))) x *
          C.rel p x (a (.inl (b,j)))) =
          (1-q)/2 * (if b = C.t x then 0 else err (2*d)) := by
      simp only [w,U,z,a,Sum.elim_inl,id_eq,box,prod_empty,mul_one,
        Code.rel,mul_assoc,← mul_sum,dist_loss]
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [h1,sum_const_zero,add_zero,h0]
    cases C.t x <;> simpa using predict_bound (2*d) q le_rfl
  · change (∑ i, w i * 2^(U i).card) < 2
    rw [Fintype.sum_sum_type]
    have h0 (u) : w (.inl u) * 2^(U (.inl u)).card = w (.inl u) := by simp [U]
    have h1 (o) : w (.inr o) * 2^(U (.inr o)).card = q * 2^d := by simp [w,U,C.size]
    simp only [h0,w0,h1,sum_const,card_univ,nsmul_eq_mul]
    have hcard : Fintype.card (Assign C.S) = 2^d := by simp [Assign,C.size]
    rw [hcard,Nat.cast_pow,Nat.cast_ofNat]
    have hprod : (2:ℝ)^d * (q * 2^d) = 1/2 := by
      simp only [q,two_mul,pow_add]
      field_simp
      ring
    linarith

end PartitionGap
