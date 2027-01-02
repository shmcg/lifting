import Lifting.Quantum.Cap
import Lifting.Quantum.Boost
/-! Main statements for two-way quantum communication with finite public
randomness and arbitrary finite prior entanglement. -/
noncomputable section
namespace Quantum
open Finset Balanced Real
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {n r q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- The schedule in each branch is fixed independently of both inputs.
Output is from the final active party and the probabilities are averaged
over the public coin. Each branch may have its own initial state. -/
def Public (r q : ℕ) (P : Answers n Z) :=
  ∃ (C : Type) (_ : Fintype C) (_ : Nonempty C) (w : C → ℝ) (F : C → Answers n Z),
    (∀ c, 0 ≤ w c) ∧ (∑ c, w c = 1) ∧ (∀ c, Entangled r q (F c)) ∧
    ∀ a x y, P a x y = ∑ c, w c * F c a x y

lemma Entangled.public {P : Answers n Z} (h : Entangled r q P) : Public r q P :=
  ⟨Unit,inferInstance,inferInstance,fun _ => 1,fun _ => P,by simp,by simp,
    fun _ => h,fun _ _ _ => by simp⟩
lemma Public.rounds {P : Answers n Z} (h : Public r q P) : r ≤ q := by
  obtain ⟨C,_,_,_,_,_,_,hf,_⟩ := h
  obtain ⟨_,hc⟩ := hf (Classical.arbitrary C)
  exact count hc.real

theorem public_sampling :
    ∃ L : ℕ, 0 < L ∧ ∀ {n r q l : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
      [Nonempty Z] (P : Answers n Z), Public r q P →
      Samples (r * (L * (q+l+1))) (law P) (eps l) := by
  obtain ⟨L,hL,h⟩ := entangled_sampling
  refine ⟨L,hL,?_⟩
  intro n r q l Z _ _ _ P hp
  obtain ⟨C,_,_,w,F,hw,hw1,hf,he⟩ := hp
  have eq : law P = fun z a => ∑ c, w c * law (F c) z a := by
    funext z a
    simp only [law,fiber,he,← mul_div_assoc,← sum_div,Finset.mul_sum]
    congr 1
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun c x => ∑ y,
      w c * (if g x y = z then F c a x y else 0))]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun y _ => by split <;> simp_all
  rw [eq]
  exact mix_samples hw hw1 (p:=fun c => law (F c)) (fun c => h _ (hf c))

def bits (ε : ℝ) : ℕ := ⌈log (ε⁻¹) / log 2⌉₊
lemma bits_ok {ε : ℝ} (h : 0 < ε) : eps (bits ε) ≤ ε := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h1 : log (ε⁻¹) ≤ (bits ε : ℝ) * log 2 := (div_le_iff₀ h2).mp (Nat.le_ceil _)
  have hh := exp_le_exp.mpr h1
  rw [exp_log (by positivity),exp_natCast_mul,exp_log (by norm_num)] at hh
  simpa only [eps,one_div,inv_inv] using one_div_le_one_div_of_le (by positivity) hh

/-- Every event on every fiber. No dependence on private space, the answer
count, the number of public coin outcomes or the initial support size. -/
theorem two_way_sampling :
    ∃ L : ℕ, 0 < L ∧ ∀ {n r q : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
      [Nonempty Z] (P : Answers n Z) (ε : ℝ), 0 < ε → Public r q P →
      Samples (min n (r * (L * (q+bits ε+1)))) (law P) ε := by
  obtain ⟨L,hL,h⟩ := public_sampling
  refine ⟨L,hL,?_⟩
  intro n r q Z _ _ _ P ε hε hp
  obtain ⟨I,_,x,l,hx,he⟩ := (h (l:=bits ε) P hp).cap
  exact ⟨I,inferInstance,x,l,hx,fun z s => (he z s).trans (bits_ok hε)⟩

/-- The success threshold is 2/3 on both sides. -/
theorem two_way_lifting :
    ∃ C : ℕ, 0 < C ∧ ∀ {n r q : ℕ} (P : Answers n Bool)
      (f : Word n → Bool) (S : Set (Word n)), Public r q P →
      Solves f S (2/3) P → ∃ Q, Decides f S (2/3) Q ∧ Q ≤ C*r*q ∧ Q ≤ C*q^2 := by
  obtain ⟨L,hL,h⟩ := public_sampling
  refine ⟨21*L,by omega,?_⟩
  intro n r q P f S hp hf
  have hr := hp.rounds
  have h5 : Decides f S (5/8) (r*(L*(q+6))) := by
    obtain ⟨I,_,x,y,hx,he⟩ := h (l:=5) P hp
    refine ⟨I,inferInstance,x,y,hx,fun z hz => ?_⟩
    have hl := (abs_le.mp (he z {f z})).1
    norm_num [eps] at hl
    linarith [promised hf z hz]
  let Q := r*(L*(q+6))
  have ht : Q+(Q+Q) ≤ 21*L*r*q := by
    by_cases hq : q = 0
    · have : r = 0 := by omega
      simp [Q,this]
    rw [show Q+(Q+Q) = r*(L*(3*(q+6))) by unfold Q; ring,
        show 21*L*r*q = r*(L*(21*q)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  refine ⟨_,boost h5,ht,ht.trans ?_⟩
  rw [sq,← mul_assoc]; gcongr

theorem two_way_lower_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ {n r q m : ℕ} (P : Answers n Bool)
      (f : Word n → Bool) (S : Set (Word n)), Public r q P →
      Solves f S (2/3) P → (∀ Q, Decides f S (2/3) Q → m ≤ Q) →
        m ≤ C*r*q ∧ m ≤ C*q^2 := by
  obtain ⟨C,hC,h⟩ := two_way_lifting
  refine ⟨C,hC,?_⟩
  intro n r q m P f S hp hf hm
  obtain ⟨Q,hq,h1,h2⟩ := h P f S hp hf
  exact ⟨(hm Q hq).trans h1,(hm Q hq).trans h2⟩
end Quantum
