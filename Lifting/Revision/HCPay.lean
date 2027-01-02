import Lifting.Arbitrary.Expansion
import Lifting.Balanced.SOSBasic

/-! Paying a signed weighted Fourier bound with a constant, keeping an exact
nonnegative expansion and controlling the exponentially weighted active mass. -/
noncomputable section
namespace BaseLimit.UnitCost
open Finset Balanced Balanced.Positive
open scoped Classical BigOperators

variable {n : ℕ} {l C D : ℝ} {f g : Word n → ℝ}

lemma weaken (h : Nonempty (Expansion l C f)) (hd : C ≤ D) :
    Nonempty (Expansion l D f) := by
  obtain ⟨E⟩ := h
  exact ⟨⟨E.I,E.fin,E.s,E.c,E.nn,E.eq,fun z => (E.price z).trans hd⟩⟩

lemma const_exp (h : 0 ≤ C) : Nonempty (Expansion l C (fun _ : Word n => C)) := by
  refine ⟨⟨Unit,inferInstance,fun _ _ => none,fun _ => C,fun _ => h,?_,?_⟩⟩
  · simp [cube,lit]
  · simp [cube,width,width1,lit]

lemma add_exp (h : Nonempty (Expansion l C f)) (h' : Nonempty (Expansion l D g)) :
    Nonempty (Expansion l (C+D) (fun z => f z + g z)) := by
  obtain ⟨E⟩ := h
  obtain ⟨F⟩ := h'
  let := E.fin
  let := F.fin
  refine ⟨⟨E.I ⊕ F.I,inferInstance,Sum.elim E.s F.s,Sum.elim E.c F.c,
    fun i => by cases i; exact E.nn _; exact F.nn _,?_,?_⟩⟩
  · intro z; simp [Fintype.sum_sum_type,E.eq,F.eq]
  · intro z
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
    exact add_le_add (E.price z) (F.price z)

lemma mul_exp (h : Nonempty (Expansion l C f)) (hd : 0 ≤ D) :
    Nonempty (Expansion l (D*C) (fun z => D * f z)) := by
  obtain ⟨E⟩ := h
  let := E.fin
  refine ⟨⟨E.I,E.fin,E.s,fun i => D * E.c i,fun i => mul_nonneg hd (E.nn i),?_,?_⟩⟩
  · intro z; simp only [E.eq,mul_sum,mul_assoc]
  · intro z
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (E.price z) hd)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def maskLit (s : Finset (Fin n)) (v : s → Bool) (i : Fin n) : Option Bool :=
  if h : i ∈ s then some (v ⟨i,h⟩) else none

lemma maskLit_width (s : Finset (Fin n)) (v : s → Bool) : width (maskLit s v) = s.card := by
  have h (i) : width1 (maskLit s v i) = if i ∈ s then 1 else 0 := by
    by_cases hi : i ∈ s <;> simp [width1,maskLit,hi]
  simp [width,h,sum_ite_mem]

lemma maskLit_cube (s : Finset (Fin n)) (v : s → Bool) (z : Word n) :
    cube (maskLit s v) z = if v = (fun i : s => z i) then 1 else 0 := by
  split
  · next he =>
    subst v
    refine prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [maskLit,lit,hi]
  · next he =>
    obtain ⟨⟨i,hi⟩,h⟩ := Function.ne_iff.mp he
    refine prod_eq_zero (mem_univ i) ?_
    simp [maskLit,lit,hi,h]

lemma char_exp (hl : 1 ≤ l) (s : Finset (Fin n)) (c : ℝ) :
    Nonempty (Expansion l (2 * (l^s.card * |c|)) (fun z => |c| + c * chi s z)) := by
  let a := fun v : s → Bool => |c| + c * ∏ i, sgn (v i)
  have h (v : s → Bool) : |c * ∏ i, sgn (v i)| = |c| := by
    rw [abs_mul,Finset.abs_prod,prod_eq_one,mul_one]
    intro i _
    cases v i <;> simp [sgn]
  refine ⟨⟨s → Bool,inferInstance,maskLit s,a,fun v => ?_,?_,?_⟩⟩
  · unfold a
    linarith only [h v,neg_le_abs (c * ∏ i, sgn (v i))]
  · intro z
    simp only [maskLit_cube,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,a,chi]
    rw [← Finset.prod_attach s (fun i => sgn (z i))]
    rfl
  · intro z
    simp only [maskLit_width,maskLit_cube,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    let v : s → Bool := fun i => z i
    have hv : a v ≤ 2*|c| := by
      unfold a
      linarith only [h v,le_abs_self (c * ∏ i, sgn (v i))]
    exact (mul_le_mul_of_nonneg_left hv (pow_nonneg (zero_le_one.trans hl) _)).trans_eq (by ring)

lemma pay (hl : 1 ≤ l) (hf : weightedMass l f ≤ C) :
    Nonempty (Expansion l (C+2 * weightedMass l f) (fun z => C + f z)) := by
  let a := ∑ s, |fourier f s|
  have ha : a ≤ C := by
    refine le_trans (sum_le_sum fun s _ => ?_) hf
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hl)
  have h := combine _ _ (fun s => char_exp hl s (fourier f s))
  simp only [← mul_sum,sum_add_distrib,Swap.inversion] at h
  have e : (fun z => C + f z) = fun z => C-a + (a + f z) := by funext; ring
  rw [e]
  exact weaken (add_exp (const_exp (sub_nonneg.mpr ha)) h) (by
    unfold weightedMass a
    linarith [show 0 ≤ ∑ s, |fourier f s| from sum_nonneg fun _ _ => abs_nonneg _])

lemma wm_plus (hl : 0 ≤ l) (f g : Word n → ℝ) :
    weightedMass l (fun z => f z + g z) ≤ weightedMass l f + weightedMass l g := by
  simp only [weightedMass,fourier,add_mul,expect_add_distrib,← sum_add_distrib,← mul_add]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hl _)

lemma wm_mono {l' : ℝ} (hl : 0 ≤ l) (hle : l ≤ l') (f : Word n → ℝ) :
    weightedMass l f ≤ weightedMass l' f :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hle _) (abs_nonneg _)

end BaseLimit.UnitCost
