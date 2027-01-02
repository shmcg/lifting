import Lifting.Balanced.SOS
/-! Pure-state query circuits in Gram form. Zero-cost steps preserve all
pairwise inner products. A batch of k phase queries computes parities on
sets of size at most k. Extra coordinates can be used for zero padding. -/
noncomputable section
namespace Quantum
open Balanced Finset
variable {n : ℕ} {I J K Z : Type} [Fintype I] [Fintype J] [Fintype K]
abbrev Vec (I : Type) := I → ℝ
def ip (u v : Vec I) := ∑ i, u i*v i
def err (u v : Vec I) := ∑ i, (u i-v i)^2
def EqG (x : Z → Vec I) (y : Z → Vec J) := ∀ a b, ip (x a) (x b) = ip (y a) (y b)
lemma pol (u v : Vec I) : err u v = ip u u + ip v v - 2*ip u v := by
  simp only [err,ip,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma tri (x y z : Vec I) : err x z ≤ 2*err x y + 2*err y z := by
  simp only [err,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - 2*y i + z i)]

lemma flipIp (u v : Vec I) : ip u v = ip v u := by simp [ip,mul_comm]
lemma ipSub (x y z : Vec I) : ip x (y-z) = ip x y - ip x z := by
  simp [ip,mul_sub, sum_sub_distrib]

def reflV (d x : Vec I) : Vec I := fun i => x i - 2 * ip x d / ip d d * d i

lemma reflIso (d x y : Vec I) : ip (reflV d x) (reflV d y) = ip x y := by
  let a := 2*ip x d/ip d d
  let b := 2*ip y d/ip d d
  have h : ip (reflV d x) (reflV d y) =
      ip x y - b*ip x d - a*ip y d + (a*b)*ip d d := by
    simp only [ip, Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by
      change (x i-a*d i)*(y i-b*d i) = _
      ring
  rw [h]
  unfold a b
  by_cases hd : ip d d = 0
  · simp [hd]
  field_simp
  ring

lemma reflection (x y : Vec I) (h : ip x x = ip y y) :
    reflV (x-y) x = y := by
  have hd : ip (x-y) (x-y) = 2*ip x (x-y) := by
    rw [ipSub,flipIp _ x,flipIp _ y,ipSub,ipSub,flipIp y x,h]
    ring
  by_cases hz : ip (x-y) (x-y) = 0
  · have ht (i : I) : (x i-y i)^2 ≤ ip (x-y) (x-y) := by
      simp only [ip, Pi.sub_apply, ← sq]
      exact single_le_sum (f:=fun j => (x j-y j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    funext i
    simp only [reflV,hz,div_zero,zero_mul,sub_zero]
    nlinarith [ht i]
  funext i
  simp only [reflV,← hd, div_self hz,one_mul, Pi.sub_apply,sub_sub_cancel]

/-- A common orthogonal change of basis, constructed by successive reflections. -/
lemma align (x y : Z → Vec I) (h : EqG x y) (s : Finset Z) :
    ∃ U : Vec I → Vec I, (∀ u v, ip (U u) (U v) = ip u v) ∧ ∀ z ∈ s, U (x z) = y z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,fun _ _ => rfl,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨U,hU,hs⟩ := ih
    refine ⟨fun v => reflV (U (x a)-y a) (U v),fun u v => (reflIso _ _ _).trans (hU _ _),?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact reflection _ _ ((hU _ _).trans (h _ _))
    have he : ip (U (x z)) (U (x a)-y a) = 0 := by
      rw [ipSub,hU,h,hs z hz,sub_self]
    funext i
    simp [reflV,he,congrFun (hs z hz) i]

def pad (J : Type) (v : Vec I) : Vec (I ⊕ J) := Sum.elim v (fun _ => 0)
lemma padIp (u v : Vec I) : ip (pad J u) (pad J v) = ip u v := by
  simp [ip,pad,Fintype.sum_sum_type]
lemma padErr (u v : Vec I) : err (pad J u) (pad J v) = err u v := by
  simp [pol,padIp]

inductive Run (n : ℕ) : {I : Type} → [Fintype I] → ℕ → (Word n → Vec I) → Prop
| start {I : Type} [Fintype I] (x : Vec I) (h : ip x x = 1) : Run n 0 (fun _ => x)
| free {I J : Type} [Fintype I] [Fintype J] {x : Word n → Vec I} {y : Word n → Vec J}
    {q} (hx : Run n q x) (h : EqG x y) : Run n q y
| phase {I : Type} [Fintype I] {x : Word n → Vec I} {q k} (hx : Run n q x)
    (s : I → Finset (Fin n)) (hs : ∀ i, (s i).card ≤ k) :
    Run n (q+k) (fun z i => x z i * chi (s i) z)

def Near (q : ℕ) (x : Word n → Vec I) (e : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (y : Word n → Vec (I ⊕ J)), Run n q y ∧
    ∀ z, err (y z) (pad J (x z)) ≤ e

variable {x : Word n → Vec I} {y : Word n → Vec J} {q k : ℕ} {e : ℝ}

lemma Near.free (hx : Near q x e) (h : EqG x y) : Near q y e := by
  classical
  obtain ⟨K,_,v,hv,he⟩ := hx
  let left (u : Vec (I ⊕ K)) : Vec (J ⊕ (I ⊕ K)) := Sum.elim (fun _ => 0) u
  have hl (a b) : ip (left a) (left b) = ip a b := by simp [ip,left,Fintype.sum_sum_type]
  obtain ⟨U,hU,hu⟩ := align (fun z => left (pad K (x z)))
    (fun z => pad (I ⊕ K) (y z)) (fun a b => by rw [hl,padIp,padIp,h]) univ
  refine ⟨_,inferInstance,fun z => U (left (v z)),.free hv (fun a b => by rw [hU,hl]),fun z => ?_⟩
  rw [← hu z (mem_univ _),pol,hU,hU,hU,hl,hl,hl,← pol]
  exact he z

lemma chiSq (s : Finset (Fin n)) (z : Word n) : chi s z ^ 2 = 1 := by
  rw [chi, ← prod_pow]
  exact prod_eq_one fun i _ => by unfold sgn; split <;> norm_num

lemma Near.phase (hx : Near q x e) (s : I → Finset (Fin n)) (hs : ∀ i, (s i).card ≤ k) :
    Near (q+k) (fun z i => x z i * chi (s i) z) e := by
  obtain ⟨K,_,v,hv,he⟩ := hx
  let t : I ⊕ K → Finset (Fin n) := Sum.elim s (fun _ => ∅)
  refine ⟨_,inferInstance,_,.phase hv t (by rintro (i|j); exact hs i; simp [t]),fun z => ?_⟩
  apply le_trans _ (he z)
  apply sum_le_sum
  rintro (i|j) _
  · simp only [pad,t,Sum.elim_inl,← sub_mul,mul_pow,chiSq,mul_one,le_refl]
  · simp [pad,t,chi]

lemma Near.change {w : Word n → Vec I} {b : ℝ} (hx : Near q x e)
    (h : ∀ z, err (x z) (w z) ≤ b) : Near q w (2*e+2*b) := by
  obtain ⟨K,_,v,hv,he⟩ := hx
  refine ⟨K, inferInstance,v,hv,fun z => (tri _ (pad K (x z)) _).trans ?_⟩
  rw [padErr]
  gcongr
  · exact he z
  · exact h z
end Quantum
