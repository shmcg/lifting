import Lifting.Quantum.Entangled
/-! Closure of the query model under mixtures with input-independent weights. -/
noncomputable section
namespace Quantum
open Finset Balanced Balanced.Swap Real
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {n q k : ℕ} {I J C Z : Type} [Fintype I] [Fintype J] [Fintype C]
  [Fintype Z] [DecidableEq Z]

lemma peelMask (s : Masks n) (h : s.card ≤ k+1) :
    ∃ a b : Masks n, a.card ≤ k ∧ b.card ≤ 1 ∧ ∀ z, chi s z = chi a z * chi b z := by
  by_cases he : s = ∅
  · subst s; exact ⟨∅,∅,by simp [chi]⟩
  obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp he
  refine ⟨s.erase i,{i},by rw [card_erase_of_mem hi]; omega,by simp,?_⟩
  intro z; unfold chi
  rw [prod_singleton,prod_erase_mul _ _ hi]

def OneStep (q : ℕ) (x : Word n → Vec I) :=
  ∃ (J : Type) (_ : Fintype J) (y : Word n → Vec J) (s : J → Masks n),
    Run n q y ∧ (∀ j, (s j).card ≤ 1) ∧ EqG (fun z j => y z j * chi (s j) z) x
lemma Run.step {x : Word n → Vec I} (h : Run n k x) :
    (k = 0 → ∀ z t, ip (x z) (x t) = 1) ∧ (∀ q, k = q+1 → OneStep q x) := by
  induction h with
  | start x h => exact ⟨fun _ _ _ => h,fun _ e => by omega⟩
  | free _ hh ih =>
    refine ⟨fun he z t => (hh z t).symm.trans (ih.1 he z t),?_⟩
    intro q hq
    obtain ⟨K,_,y,s,hy,hs,he⟩ := ih.2 q hq
    exact ⟨K,inferInstance,y,s,hy,hs,fun z t => (he z t).trans (hh z t)⟩
  | @phase I _ x q k hx s hs ih =>
    cases k with
    | zero =>
      have hz (i) : s i = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hs i))
      simpa only [hz,chi,prod_empty,mul_one,Nat.add_zero] using ih
    | succ k =>
      refine ⟨fun h => by omega,?_⟩
      intro p hp
      rw [show p=q+k by omega]
      choose a b ha hb he using fun i => peelMask _ (hs i)
      refine ⟨I,inferInstance,_,b,hx.phase a ha,hb,?_⟩
      intro z t
      simp only [he,mul_assoc]

def blend (w : C → ℝ) {D : C → Type} (x : ∀ c, Word n → Vec (D c)) :
    Word n → Vec (Σ c, D c) := fun z i => √(w i.1) * x i.1 z i.2
lemma blendIp {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) {D : C → Type} [∀ c, Fintype (D c)]
    (x : ∀ c, Word n → Vec (D c)) (z t : Word n) :
    ip (blend w x z) (blend w x t) = ∑ c, w c * ip (x c z) (x c t) := by
  simp only [ip,blend,Fintype.sum_sigma,Finset.mul_sum]
  exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => by
    rw [mul_mul_mul_comm,← sq,sq_sqrt (hw c)]
lemma Run.blend {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    {D : C → Type} [∀ c, Fintype (D c)] {x : ∀ c, Word n → Vec (D c)}
    (h : ∀ c, Run n q (x c)) : Run n q (Quantum.blend w x) := by
  induction q generalizing D with
  | zero =>
    let v : Vec Unit := fun _ => 1
    refine (Run.start v (by simp [v,ip])).free ?_
    intro z t
    rw [blendIp hw]
    simp only [fun c => (h c).step.1 rfl z t,mul_one,hw1]
    simp [ip,v]
  | succ q ih =>
    choose K fk y s hy hs he using fun c => (h c).step.2 q rfl
    have hh := (ih hy).phase (fun i => s i.1 i.2) (fun i => hs i.1 i.2)
    apply hh.free
    intro z t
    have eq (a : Word n) : (fun i : Σ c, K c =>
        Quantum.blend w y a i * chi (s i.1 i.2) a) =
        Quantum.blend w (fun c a i => y c a i * chi (s c i) a) a := by
      funext i; simp [Quantum.blend,mul_assoc]
    dsimp only
    rw [eq,eq,blendIp hw,blendIp hw]
    exact sum_congr rfl fun c _ => congrArg (w c * ·) (he c z t)

lemma mix_samples {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    {p : C → Word n → Z → ℝ} {ε : ℝ} (h : ∀ c, Samples q (p c) ε) :
    Samples q (fun z a => ∑ c, w c * p c z a) ε := by
  choose D fd x l hx he using h
  refine ⟨_,inferInstance,_,fun i => l i.1 i.2,Run.blend hw hw1 hx,?_⟩
  intro z s
  have hp (a : Z) : prob (blend w x z) (fun i => l i.1 i.2) a =
      ∑ c, w c * prob (x c z) (l c) a := by
    simp only [prob,blend,Fintype.sum_sigma,Finset.mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun i _ => ?_
    split <;> simp [mul_pow,sq_sqrt (hw c)]
  simp_rw [hp]
  rw [sum_comm,sum_comm (s:=s),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b:=∑ c, w c * ε)
  · refine sum_le_sum fun c _ => ?_
    rw [← Finset.mul_sum,← Finset.mul_sum,← mul_sub,abs_mul,abs_of_nonneg (hw c)]
    exact mul_le_mul_of_nonneg_left (he c z s) (hw c)
  rw [← Finset.sum_mul,hw1,one_mul]
end Quantum
