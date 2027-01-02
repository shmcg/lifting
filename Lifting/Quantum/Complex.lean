import Lifting.Quantum.Lifting
/-! Complex history amplitudes. Recording a basis component of a sent message
enlarges the history, without ever measuring it. Local moves preserve the Gram
matrix on the reachable family, which is the isometry condition on its span. -/
noncomputable section
namespace Quantum.Comm
open Finset Matrix Balanced
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1200000
variable {n q r s : ℕ} {R S I J M Z : Type} [Fintype R] [Fintype S] [Fintype I]
  [Fintype J] [Fintype M] [DecidableEq M] [Fintype Z]

abbrev Family (n : ℕ) (I R : Type) := Input n → Matrix I R ℂ
def gram (A : Matrix I R ℂ) := Aᴴ * A
def mass (A : Matrix I R ℂ) := ∑ i, ∑ j, Complex.normSq (A i j)
def born (A : Matrix I R ℂ) (B : Matrix J R ℂ) :=
  ∑ i, ∑ j, Complex.normSq (∑ h, A i h * B j h)
def takeMsg (M : Type) [DecidableEq M] (B : Family n J R) : Family n (J × M) (R × M) :=
  fun y => Matrix.of fun a b => if a.2 = b.2 then B y a.1 b.1 else 0

/-- Fixed schedule, arbitrary private memory. A stop is an isometry with
an answer register. A send is an isometry into memory times message. -/
inductive Interaction (n : ℕ) (Z : Type) [Fintype Z] :
    {R I J : Type} → [Fintype R] → [Fintype I] → [Fintype J] →
    Family n I R → Family n J R → ℕ → ℕ → Answers n Z → Prop
| stop {R I J K : Type} [Fintype R] [Fintype I] [Fintype J] [Fintype K]
    {A : Family n I R} {B : Family n J R} (C : Z → Family n K R)
    (hc : ∀ x, ∑ a, gram (C a x) = gram (A x)) :
    Interaction n Z A B 0 0 (fun a x y => born (C a x) (B y))
| send {R I J K : Type} [Fintype R] [Fintype I] [Fintype J] [Fintype K]
    {A : Family n I R} {B : Family n J R} {b r q : ℕ} (hb : 0 < b)
    (T : Family n K (R × Fin (2^b)))
    (hs : ∀ x i j, ∑ m, gram (T x) (i,m) (j,m) = gram (A x) i j)
    {P : Answers n Z}
    (rest : Interaction n Z (takeMsg (Fin (2^b)) B) T r q P) :
    Interaction n Z A B (r+1) (b+q) (trans P)

/-- The initial bipartite vector is the coefficient matrix a. The second
party's support has dimension at most 2^s. In particular s=0 is unassisted. -/
def Protocol (s r q : ℕ) (P : Answers n Z) : Prop :=
  ∃ (R I : Type) (_ : Fintype R) (_ : Fintype I) (_ : DecidableEq R) (_ : Nonempty R)
    (a : Matrix I R ℂ), Fintype.card R ≤ 2^s ∧ mass a = 1 ∧
      Interaction n Z (fun _ => a) (fun _ => (1 : Matrix R R ℂ)) r q P

lemma born_dot (A : Matrix I R ℂ) (B : Matrix J R ℂ) :
    born A B = ∑ h, ∑ k, (gram A h k * gram B h k).re := by
  have h (z : ℂ) : Complex.normSq z = (Star.star z * z).re := by
    simp [Complex.normSq_apply,Complex.mul_re]
  simp only [born,h,star_sum,star_mul,gram,Matrix.mul_apply,conjTranspose_apply,
    Finset.sum_mul_sum,Complex.re_sum]
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1; ring

def block (c i j : Bool) (z : ℂ) : ℝ :=
  let t := if c then (1/2:ℝ) else 1
  let y := if c then z.im else -z.im
  t * (if i = j then z.re else if i then y else -y)

def lift (c : Bool) (e : S ≃ R × Bool) (A : Matrix R R ℂ) : Matrix S S ℝ :=
  Matrix.of fun i j => block c (e i).2 (e j).2 (A (e i).1 (e j).1)

lemma block_sum {U : Type} [Fintype U] (c i j : Bool) (f : U → ℂ) :
    block c i j (∑ a, f a) = ∑ a, block c i j (f a) := by
  cases c <;> cases i <;> cases j <;>
    simp [block,Complex.re_sum,Complex.im_sum,Finset.mul_sum]

def raw (c : Bool) (e : S ≃ R × Bool) (A : Matrix I R ℂ) : Matrix (I × Bool) S ℝ :=
  Matrix.of fun a j =>
    let z := A a.1 (e j).1
    let y := if c then z.im else -z.im
    if a.2 = (e j).2 then z.re else if a.2 then y else -y

omit [Fintype R] [Fintype S] in
lemma lift_psd (c : Bool) (e : S ≃ R × Bool) (A : Matrix I R ℂ) :
    (lift c e (gram A)).PosSemidef := by
  let t := if c then (1/2:ℝ) else 1
  have ht : 0 ≤ t := by unfold t; split <;> norm_num
  have he : lift c e (gram A) = t • ((raw c e A)ᴴ * raw c e A) := by
    ext i j
    simp only [lift,gram,Matrix.of_apply,Matrix.mul_apply,conjTranspose_apply,
      block_sum,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,Finset.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    cases c <;> cases hi : (e i).2 <;> cases hj : (e j).2 <;>
      simp [block,raw,hi,hj,t,Complex.mul_re,Complex.mul_im] <;> ring
  rw [he]
  exact (posSemidef_conjTranspose_mul_self _).smul ht

lemma lift_dot (c : Bool) (e : S ≃ R × Bool) (A B : Matrix R R ℂ) :
    dot (lift c e A) (lift (!c) e B) = ∑ h, ∑ k, (A h k * B h k).re := by
  unfold dot
  simp only [lift,Matrix.of_apply]
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm,← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => by
    cases c <;> simp [block,Complex.mul_re] <;> ring

def next (e : S ≃ R × Bool) (M : Type) : S × M ≃ (R × M) × Bool where
  toFun p := (((e p.1).1,p.2),(e p.1).2)
  invFun p := (e.symm (p.1.1,p.2),p.1.2)
  left_inv p := by simp
  right_inv p := by simp

def tab (c : Bool) (e : S ≃ R × Bool) (A : Family n I R) : Table n S :=
  fun x => lift c e (gram (A x))

omit [Fintype R] [Fintype S] in
lemma tab_take (c : Bool) (e : S ≃ R × Bool) (B : Family n J R) :
    tab c (next e M) (takeMsg M B) = carry M (tab c e B) := by
  have he (x : Input n) (i j : R × M) :
      gram (takeMsg M B x) i j = if i.2=j.2 then gram (B x) i.1 j.1 else 0 := by
    simp only [gram,takeMsg,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,
      Fintype.sum_prod_type,apply_ite Star.star,star_zero,ite_mul,zero_mul,
      sum_ite_eq',mem_univ,ite_true]
    split <;> simp_all
  funext x
  ext i j
  simp only [tab,carry,lift,Matrix.of_apply,he,next,Equiv.coe_fn_mk]
  by_cases h : i.2 = j.2
  · simp [h]
  · simp [h,block]

theorem Interaction.realize {A : Family n I R} {B : Family n J R} {P : Answers n Z}
    (h : Interaction n Z A B r q P) (c : Bool) (e : S ≃ R × Bool) :
    Play n Z (tab c e A) (tab (!c) e B) r q P := by
  induction h generalizing c S with
  | @stop R I J K _ _ _ _ A B C hc =>
    have he : (fun a x y => born (C a x) (B y)) =
        (fun a x y => dot (tab c e (C a) x) (tab (!c) e B y)) := by
      funext a x y
      rw [born_dot,tab,tab,lift_dot]
    rw [he]
    refine .stop _ (fun a x => lift_psd _ _ _) (fun x => ?_)
    ext i j
    rw [Matrix.sum_apply]
    simp only [tab,lift,Matrix.of_apply,← hc x,Matrix.sum_apply,block_sum]
  | @send R I J K _ _ _ _ A B b r q hb T hs P rest ih =>
    specialize ih (!c) (next e (Fin (2^b)))
    rw [Bool.not_not,tab_take] at ih
    refine .send hb _ (fun x => lift_psd _ _ _) ?_ ih
    intro x i j
    simp only [tab,lift,Matrix.of_apply,next,Equiv.coe_fn_mk,← hs x,block_sum]

lemma lift_trace (A : Matrix I R ℂ) :
    (lift true (Equiv.refl (R × Bool)) (gram A)).trace = mass A := by
  simp only [Matrix.trace,diag_apply,Fintype.sum_prod_type,lift,Matrix.of_apply,
    Equiv.refl_apply,Fintype.sum_bool,block,ite_true,gram,Matrix.mul_apply,
    conjTranspose_apply,Complex.re_sum,mass]
  rw [sum_comm (f:=fun i j => Complex.normSq (A i j))]
  refine sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_apply,Complex.mul_re]
  ring

omit [Fintype R] in
lemma lift_one [DecidableEq R] :
    lift false (Equiv.refl (R × Bool)) (1 : Matrix R R ℂ) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j <;> cases a <;> cases b <;> simp [lift,block,Matrix.one_apply,h]

theorem Protocol.real {P : Answers n Z} (h : Protocol s r q P) :
    Quantum.Protocol (s+1) r q P := by
  obtain ⟨R,I,_,_,_,_,a,hR,ha,hp⟩ := h
  have hh := hp.realize true (Equiv.refl (R × Bool))
  have h1 : tab false (Equiv.refl (R × Bool)) (fun _ : Input n => (1 : Matrix R R ℂ)) =
      fun _ => (1 : Matrix (R × Bool) (R × Bool) ℝ) := by
    funext x; simp only [tab,gram,conjTranspose_one,Matrix.one_mul,lift_one]
  rw [show (!true) = false by rfl,h1] at hh
  refine ⟨R × Bool,inferInstance,inferInstance,inferInstance,_,?_,lift_psd true (Equiv.refl _) a,(lift_trace a).trans ha,hh⟩
  rw [Fintype.card_prod,Fintype.card_bool,pow_succ]
  exact Nat.mul_le_mul_right _ hR
end Quantum.Comm
