import Lifting.Revision.Power
import Lifting.Revision.PartitionQuery
import Lifting.Balanced.Fiber

/-! Fractional rectangle partitions for the selector powers. -/
noncomputable section
namespace PartitionGap
open Finset Balanced SelectorPower
open scoped BigOperators

variable {l n d r k : ℕ} {ι : Type} [Fintype ι]
abbrev Input (n k : ℕ) := Fin n → Letter k

/-- A finite, weighted, labeled family of rectangles, with exact normalization
and the pointwise error budget. Each indicator factors as u(x) v(y). -/
structure Comm (hk : 0 < k) (R : Word n → Answer l → ℝ) (e : ℝ) (ι : Type) [Fintype ι] where
  w : ι → ℝ
  u : ι → Input n k → ℝ
  v : ι → Input n k → ℝ
  a : ι → Answer l
  nn : ∀ i, 0 ≤ w i
  row : ∀ i x, u i x = 0 ∨ u i x = 1
  col : ∀ i y, v i y = 0 ∨ v i y = 1
  unit : ∀ x y, ∑ i, w i * (u i x * v i y) = 1
  bound : ∀ x y, ∑ i, w i * (u i x * v i y) * R (out hk x y) (a i) ≤ e

def Comm.cost {hk : 0 < k} {R : Word n → Answer l → ℝ} {e : ℝ} (P : Comm hk R e ι) : ℝ :=
  ∑ i, P.w i

def prof (hk : 0 < k) (u v : Input n k → ℝ) : Word n → ℝ :=
  profile (gadget k hk) (fun x y => u x * v y)

lemma Comm.mass {hk : 0 < k} {R : Word n → Answer l → ℝ} {e : ℝ} (P : Comm hk R e ι) :
    ∑ i, P.w i * (𝔼 x, 𝔼 y, P.u i x * P.v i y) = 1 := by
  simp only [mul_expect, ← expect_sum_comm, P.unit, Fintype.expect_const]

lemma Comm.average {hk : 0 < k} {R : Word n → Answer l → ℝ} {e : ℝ}
    (P : Comm hk R e ι) (z : Word n) :
    ∑ i, P.w i * prof hk (P.u i) (P.v i) z * R z (P.a i) ≤ e := by
  simp only [prof,profile_eq_fiber,mul_expect,expect_mul,← expect_sum_comm]
  apply le_trans _ (expect_const (fiber_nonempty (gadget k hk) z) e).le
  apply expect_le_expect
  intro a ha
  have h : out hk a.1 a.2 = z := by
    have h' := (mem_filter.mp ha).2
    funext i
    unfold out
    rw [h' i]
    cases z i <;> norm_num [sgn]
  simpa only [h] using P.bound a.1 a.2

lemma comm_drop (C : Code n d r) (hd : 0 < d) (b : Code.Syn r)
    (hk : 5 ≤ k) (u v : Input n k → ℝ)
    (hu : ∀ x, u x = 0 ∨ u x = 1) (hv : ∀ y, v y = 0 ∨ v y = 1) :
    (𝔼 x, 𝔼 y, u x * v y) ≤
      (𝔼 z, C.rho b z * prof (by omega) u v z) + (1/5:ℝ)^d := by
  let f := prof (by omega) u v
  let g := fun (s : Finset (Fin n)) (z : Word n) =>
    if 0 < s.card ∧ s.card < d then fourier f s * chi s z else 0
  have hg (s : Finset (Fin n)) : (𝔼 z, C.rho b z * g s z) = 0 := by
    by_cases hs : 0 < s.card ∧ s.card < d
    · simp only [g, ite_eq_left hs,mul_left_comm (C.rho _ _) (fourier _ _),← mul_expect,
        C.rho_chi b s hs.1 hs.2,mul_zero]
    · simp only [g,ite_eq_right hs,mul_zero,Fintype.expect_const]
  have ht (z : Word n) : (𝔼 x, 𝔼 y, u x * v y) + ∑ s, g s z ≤ f z + (1/5:ℝ)^d :=
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (SelectorPower.tail hk d u v hu hv z)).2
  have h := expect_le_expect (s := univ)
    (fun z _ => mul_le_mul_of_nonneg_left (ht z) (C.rho_nn b z))
  simp only [mul_add,mul_sum,expect_add_distrib,expect_sum_comm,hg,sum_const_zero,
    add_zero,← expect_mul,C.rho_mean hd,one_mul] at h
  exact h

theorem comm_lower (C : Code n d r) (hd : 0 < d) (hk : 5 ≤ k)
    (p : Vec r → Row (2*d)) (hp : Function.Surjective p)
    (P : Comm (show 0 < k by omega) (C.rel p) (1/3+δ d) ι) :
    (5/4:ℝ)^d / 48 ≤ P.cost := by
  have h := distributed C hd p hp P.w (fun i => 𝔼 x, 𝔼 y, P.u i x * P.v i y)
    (fun _ => 1) P.a (fun i => prof (by omega) (P.u i) (P.v i))
    (1/3 + δ d) ((1/5)^d) P.nn (by intros; positivity) P.mass
    (fun b i => by rw [mul_one]; exact comm_drop C hd b hk _ _ (P.row i) (P.col i)) P.average
  simp only [err_gap, mul_one] at h
  have h2 : (2:ℝ)^(2*d) = 4^d := by rw [pow_mul]; norm_num
  have he : 1/(24*(4:ℝ)^d) ≤ 1/(6*m (2*d)) := by
    apply one_div_le_one_div_of_le (mul_pos (by norm_num) (m_pos _))
    unfold m; rw [h2]; linarith [one_le_pow₀ (n:=d) (by norm_num : (1:ℝ) ≤ 4)]
  have h' : 1/(48*(4:ℝ)^d) ≤ (1/5:ℝ)^d * P.cost := by
    have hx : 1/(24*(4:ℝ)^d) = 2 * (1/(48*(4:ℝ)^d)) := by field_simp; ring
    unfold δ at h
    unfold Comm.cost
    linarith
  rw [div_pow,one_pow] at h'
  rw [div_pow]
  field_simp at h' ⊢
  linarith

abbrev Cell (Ω : Type) (l : ℕ) := Ω × Label l × Bool × Bool

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

def weight (i : Cell Ω l) := dist i.2.1 / (Fintype.card Ω : ℝ)
def left (A : Ω → Bool) (i : Cell Ω l) : ℝ := if i.2.2.1 = A i.1 then 1 else 0
def right (B : Ω → Bool) (i : Cell Ω l) : ℝ := if i.2.2.2 = B i.1 then 1 else 0
def guess (i : Cell Ω l) : Answer l := (i.2.2.1 ^^ i.2.2.2, i.2.1)

lemma four_cells (A B : Bool) (w : ℝ) (h : Bool → ℝ) :
    (∑ a : Bool, ∑ b : Bool, w * ((if a = A then 1 else 0) *
      (if b = B then 1 else 0)) * h (a ^^ b)) = w * h (A ^^ B) := by
  cases A <;> cases B <;> simp

omit [Nonempty Ω] in
lemma cell_sum (A B : Ω → Bool) (h : Answer l → ℝ) :
    (∑ i : Cell Ω l, weight i * (left A i * right B i) * h (guess i)) =
       𝔼 ω, ∑ j, dist j * h (A ω ^^ B ω, j) := by
  simp only [Fintype.sum_prod_type, weight, left,right, guess,Fintype.expect_eq_sum_div_card]
  simp only [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun ω _ => sum_congr rfl fun j _ => by
    rw [four_cells _ _ _ (fun b => h (b,j))]
    ring

lemma cell_cost (Ω : Type) [Fintype Ω] [Nonempty Ω] (l : ℕ) :
    (∑ i : Cell Ω l, weight i) = 4 := by
  simp only [Fintype.sum_prod_type,weight,sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv,← mul_sum,← sum_mul,dist_sum]
  field_simp
  norm_num

lemma pred_err (A B : Ω → Bool) (t : Bool) (R : Row l)
    (hc : (𝔼 ω, if (A ω ^^ B ω) = t then (1:ℝ) else 0) = (1+(1/2:ℝ)^l)/2) :
    (𝔼 ω, ∑ j : Label l, dist j * loss t R (A ω ^^ B ω,j)) ≤ 1/3 := by
  have ht (ω : Ω) : (∑ j : Label l, dist j * loss t R (A ω ^^ B ω,j)) =
      (1 - (if (A ω ^^ B ω) = t then 1 else 0)) * err l := by
    rw [dist_loss]; split <;> ring
  simp only [ht,← expect_mul,expect_sub_distrib,Fintype.expect_const,hc]
  rw [show 1-(1+(1/2:ℝ)^l)/2 = (1-(1/2:ℝ)^l)/2 by ring]
  apply predict_bound
  rw [div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  linarith [show (0:ℝ) < 2^l by positivity]

/-- The protocol partitions into four rectangles per seed and public label. -/
theorem comm_upper (C : Code n d r) (p : Vec r → Row d) :
    ∃ (ι : Type) (_ : Fintype ι) (P : Comm (show 0 < 1 by decide) (C.rel p) (1/3) ι),
      P.cost ≤ 4 := by
  obtain ⟨Ω,hf,hn,A,B,he⟩ := parity_upper C.S C.t C.t_sign
  refine ⟨Cell Ω d,inferInstance,⟨weight,(fun i x => left (fun ω => A ω x) i),
    (fun i y => right (fun ω => B ω y) i),guess,?_,?_,?_,?_,?_⟩,(cell_cost _ _).le⟩
  · intro i; exact div_nonneg (dist_nn _) (by positivity)
  · intro i x; unfold left; split <;> simp
  · intro i y; unfold right; split <;> simp
  · intro x y
    simpa only [mul_one,dist_sum,Fintype.expect_const] using
      cell_sum (fun ω => A ω x) (fun ω => B ω y) (fun _ : Answer d => 1)
  · intro x y
    rw [cell_sum]
    apply pred_err
    simpa only [C.size] using he x y

end PartitionGap
