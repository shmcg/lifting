import Lifting.Quantum.Boundary

noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap
open scoped BigOperators MatrixOrder
set_option maxHeartbeats 800000
variable {n q : ℕ} {Z R J I : Type} [Fintype Z] [Fintype R] [Fintype J] [Fintype I]
abbrev Answers (n : ℕ) (Z : Type) := Z → Input n → Input n → ℝ
def law (P : Answers n Z) (z : Word n) (a : Z) := fiber (P a) z
def trans (P : Answers n Z) : Answers n Z := fun a x y => P a y x

omit [Fintype Z] in
lemma law_trans (P : Answers n Z) : law (trans P) = law P := by
  funext z a; exact fiber_swap (P a) z

def Prepared (q : ℕ) (p : Word n → Z → ℝ) (E : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : Word n → Vec (Z × I)), Near q x E ∧
    ∀ z a, ∑ i, x z (a,i)^2 = p z a

def AtCut (q : ℕ) (E : ℝ) (A : Table n R) (G : Frame n J R) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : Word n → Vec I), Near q x E ∧
    ∀ z t, ip (x z) (x t) = link A G z t

lemma dotavg (A B : Table n R) (w v : Obs n) :
    dot (avg A w) (avg B v) = ∑ x, ∑ y, dist w x * dist v y * dot (A x) (B y) := by
  simp only [dot,avg,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma diagonal (A : Table n R) {B : Table n R} {G : Frame n J R} (h : Fits B G)
    (z : Word n) : link A G z z = fiber (fun x y => dot (A x) (B y)) z := by
  unfold link
  unfold Fits at h
  simp_rw [h,dotavg]
  exact fiber_eq _ _

lemma link_sum (C : Z → Table n R) {A : Table n R} (hc : ∀ x, ∑ a, C a x = A x)
    (G : Frame n J R) (z t : Word n) :
    ∑ a, link (C a) G z t = link A G z t := by
  unfold link
  rw [← expect_sum_comm]
  refine expect_congr rfl fun w _ => ?_
  let B := (G (turn z w))ᴴ * G (turn t w)
  have av : ∑ a, avg (C a) w = avg A w := by
    simp only [avg]; rw [sum_comm]; simp only [← Finset.smul_sum,hc]
  rw [← av]
  simp only [dot, Matrix.sum_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma realize (A : Table n R) (hp : ∀ x, (A x).PosSemidef) :
    ∃ F : Frame n R R, Fits A F := by
  classical
  have h (w) : 0 ≤ avg A w := sum_nonneg fun x _ =>
    ((hp x).smul (dist_nn w x)).nonneg
  choose F hF using fun w => residual _ (h w)
  exact ⟨F,hF⟩

lemma finish {A B : Table n R} {G : Frame n J R} {E : ℝ}
    (h : AtCut q E A G) (hg : Fits B G)
    (C : Z → Table n R) (hp : ∀ a x, (C a x).PosSemidef)
    (hc : ∀ x, ∑ a, C a x = A x) :
    Prepared q (law (fun a x y => dot (C a x) (B y))) E := by
  choose F hF using fun a => realize (C a) (hp a)
  let v := fun (z : Word n) (p : Z × (Obs n × R × J)) => pack (wave (F p.1) G z) p.2
  obtain ⟨I,_,x,hx,he⟩ := h
  refine ⟨_,inferInstance,v,hx.free ?_,fun z a => ?_⟩
  · intro z t
    rw [he,← link_sum C hc,ip,Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => (wave_ip (hF a) G z t).symm
  · simp only [v,sq]
    exact (wave_ip (hF a) G z z).trans (diagonal (C a) hg z)

lemma Run.unit {x : Word n → Vec I} (h : Run n q x) (z : Word n) : ip (x z) (x z) = 1 := by
  induction h with
  | start _ h => exact h
  | free _ h ih => exact (h z z).symm.trans ih
  | phase _ s _ ih =>
    simp only [ip,← sq,mul_pow,chiSq,mul_one] at *
    exact ih

def prob [DecidableEq Z] (x : Vec I) (label : I → Z) (a : Z) :=
  ∑ i, if label i = a then x i^2 else 0

/-- All event probabilities, equivalently worst-input total variation. -/
def Samples (q : ℕ) (p : Word n → Z → ℝ) (ε : ℝ) [DecidableEq Z] : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : Word n → Vec I) (label : I → Z), Run n q x ∧
    ∀ z (s : Finset Z), |(∑ a ∈ s, prob (x z) label a) - ∑ a ∈ s, p z a| ≤ ε

omit [Fintype Z] in
lemma event [DecidableEq Z] (v : Vec I) (label : I → Z) (s : Finset Z) :
    ∑ a ∈ s, prob v label a = ∑ i, if label i ∈ s then v i^2 else 0 := by
  unfold prob; rw [sum_comm]; simp

omit [Fintype Z] in
lemma measured [DecidableEq Z] (x y : Vec I) (label : I → Z) (s : Finset Z)
    {ε : ℝ} (hε : 0 ≤ ε) (hu : ε ≤ 1)
    (hx : ip x x = 1) (he : err x y ≤ ε^2 / 9) :
    |(∑ a ∈ s, prob x label a) - ∑ a ∈ s, prob y label a| ≤ ε := by
  have h : (∑ i, |x i| * |x i-y i|) ≤ ε/3 := by
    apply le_of_sq_le_sq _ (by positivity)
    have ht := sum_mul_sq_le_sq_mul_sq univ (fun i => |x i|) (fun i => |x i-y i|)
    simp only [sq_abs] at ht
    simp only [ip,← sq] at hx
    rw [hx,one_mul] at ht
    exact ht.trans (he.trans_eq (by ring))
  rw [event,event,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun i => 2*(|x i| * |x i-y i|)+(x i-y i)^2) ?_).trans ?_)
  · intro i _
    split
    · rw [← abs_mul]
      have h := le_abs_self (x i*(x i-y i))
      have g := neg_le_abs (x i*(x i-y i))
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    · rw [sub_self,abs_zero]; positivity
  · rw [sum_add_distrib,← Finset.mul_sum]
    unfold err at he
    nlinarith

lemma Prepared.samples [DecidableEq Z] [Nonempty Z] {p : Word n → Z → ℝ} {E ε : ℝ}
    (h : Prepared q p E) (hε : 0 ≤ ε) (hu : ε ≤ 1) (hb : E ≤ ε^2/9) :
    Samples q p ε := by
  obtain ⟨I,_,x,hx,hm⟩ := h
  obtain ⟨J,_,y,hy,he⟩ := hx
  let label : (Z × I) ⊕ J → Z := Sum.elim Prod.fst (fun _ => Classical.arbitrary Z)
  have hp (z : Word n) (a : Z) : prob (pad J (x z)) label a = p z a := by
    simp only [prob,pad,label,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr]
    simp only [ite_self,zero_pow (by decide : 2 ≠ 0),sum_const_zero,add_zero]
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simpa using hm z a
    · intro b _ hb; simp [hb]
  refine ⟨_,inferInstance,y,label,hy,fun z s => ?_⟩
  simpa only [hp] using measured (y z) (pad J (x z)) label s hε hu (hy.unit z) ((he z).trans hb)
end Quantum
