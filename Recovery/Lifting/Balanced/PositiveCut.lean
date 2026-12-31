import Lifting.Balanced.PositiveNoise

/-! Fourier truncation, residual levels and conical juntas on the Boolean cube. -/
noncomputable section
namespace Balanced.Positive
open Finset
open scoped BigOperators

variable {n d : ℕ}

abbrev Mask (n : ℕ) := Finset (Fin n)

def cutFourier (d : ℕ) (f : Word n → ℝ) (z : Word n) : ℝ :=
  ∑ s : Mask n, if s.card ≤ d then fourier f s * chi s z else 0

def level (d : ℕ) (f : Word n → ℝ) (z : Word n) : ℝ :=
  ∑ s : Mask n, if s.card = d then fourier f s * chi s z else 0

def mass (d : ℕ) (f : Word n → ℝ) : ℝ :=
  ∑ s : Mask n, if s.card = d then |fourier f s| else 0

lemma mass_bound {l : ℝ} (hl : 1 ≤ l) (d : ℕ) (f : Word n → ℝ) :
    l^d * mass d f ≤ weightedMass l f := by
  rw [mass, mul_sum]
  apply sum_le_sum
  intro s _
  split
  · next h => rw [h]
  · rw [mul_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)

def pre (a : Option Bool) (f : Word n → ℝ) (z : Word (n+1)) :=
  lit a (z 0) * f (Fin.tail z)

def next (s : Mask n) := s.map (Fin.succEmb n)

lemma not_mem_next (s : Mask n) : 0 ∉ next s := by simp [next]

def splitMasks (n : ℕ) : Bool × Mask n ≃ Mask (n+1) where
  toFun w := if w.1 then insert 0 (next w.2) else next w.2
  invFun s := (decide (0 ∈ s), univ.filter fun i => i.succ ∈ s)
  left_inv := by
    rintro ⟨b,s⟩
    cases b <;> ext i <;> simp [next]
  right_inv := by
    intro s
    ext i
    cases i using Fin.cases <;> by_cases h : 0 ∈ s <;> simp [next,h]

lemma shift_chi (s : Mask n) (b : Bool) (z : Word n) :
    chi (next s) (Fin.cons b z) = chi s z := by
  simp [chi, next, prod_map]

lemma shift_fourier (s : Mask n) (a : Option Bool) (f : Word n → ℝ) :
    fourier (pre a f) (next s) = ((lit a false + lit a true)/2) * fourier f s := by
  unfold fourier
  rw [Signed.mean_cons]
  simp only [pre, Fin.cons_zero, Fin.tail_cons, shift_chi]
  rw [mul_expect]
  apply expect_congr rfl
  intro z _
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num
  ring

lemma shift_fourier' (s : Mask n) (a : Option Bool) (f : Word n → ℝ) :
    fourier (pre a f) (insert 0 (next s)) = ((lit a false - lit a true)/2) * fourier f s := by
  have h (b : Bool) (z : Word n) :
      chi (insert 0 (next s)) (Fin.cons b z) = sgn b * chi s z := by
    rw [← shift_chi s b z]
    unfold chi
    rw [prod_insert (not_mem_next _), Fin.cons_zero]
  unfold fourier
  rw [Signed.mean_cons]
  simp only [pre, Fin.cons_zero, Fin.tail_cons, h]
  rw [mul_expect]
  apply expect_congr rfl
  intro z _
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  norm_num [sgn]
  ring


/-- A nonnegative function of at most d bits is the sum over those assignments
of the corresponding weighted subcube indicators. Close these under addition. -/
inductive Conical (d : ℕ) : (Word n → ℝ) → Prop
  | localTerm (s : Mask n) (h : s.card ≤ d) (f : Word n → ℝ)
      (hf : ∀ x, 0 ≤ f x) (hm : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) :
      Conical d f
  | add {f g : Word n → ℝ} (hf : Conical d f) (hg : Conical d g) :
      Conical d (fun x => f x + g x)

namespace Conical
variable {f : Word n → ℝ}

lemma const {c : ℝ} (hc : 0 ≤ c) : Conical (n := n) d (fun _ => c) :=
  .localTerm ∅ (by simp) _ (fun _ => hc) (fun _ _ _ => rfl)

lemma scale {a : ℝ} (ha : 0 ≤ a) (h : Conical d f) :
    Conical d (fun x => a * f x) := by
  induction h with
  | localTerm s hs f hf hm =>
    exact .localTerm s hs _ (fun x => mul_nonneg ha (hf x))
      (fun x y e => congrArg (a * ·) (hm x y e))
  | add _ _ hi hj =>
    simp_rw [mul_add]
    exact .add hi hj

lemma sum {I : Type} (s : Finset I) (g : I → Word n → ℝ) (h : ∀ i, Conical d (g i)) :
    Conical d (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (n := n) (d := d) (le_refl (0:ℝ)))
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (h i) ih

lemma prefixBit {k : ℕ} (a : Option Bool) (h : Conical k f) (hk : k + width1 a ≤ d) :
    Conical d (pre a f) := by
  induction h with
  | localTerm s hs f hf hm =>
    let t : Mask (n+1) := if a = none then next s else insert 0 (next s)
    refine .localTerm t ?_ _ (fun x => mul_nonneg (lit_nn _ _) (hf _)) ?_
    · have hh : t.card = s.card + width1 a := by
        unfold t width1
        split <;> simp [card_insert_of_notMem (not_mem_next _), show (next s).card = s.card from card_map _]
      rw [hh]
      omega
    · intro x y e
      have he : lit a (x 0) = lit a (y 0) := by
        by_cases ha : a = none
        · simp [lit, ha]
        rw [e 0 (by simp [t,ha])]
      have ht : f (Fin.tail x) = f (Fin.tail y) := by
        apply hm
        intro i hi
        change x i.succ = y i.succ
        apply e
        unfold t
        split <;> simp [next,hi]
      rw [pre, pre, he,ht]
  | add _ _ hi hj =>
    unfold pre
    simp only [mul_add]
    exact .add hi hj

lemma paidLevel (f : Word n → ℝ) (d : ℕ) :
    Conical d (fun x => level d f x + mass d f) := by
  simp only [level, mass, ← sum_add_distrib]
  apply sum
  intro s
  by_cases hs : s.card = d
  · simp only [hs, ↓reduceIte]
    refine .localTerm s hs.le _ ?_ ?_
    · intro x
      have he : |chi s x| = 1 := by
        rw [chi, abs_prod]
        apply prod_eq_one
        intro i _
        cases x i <;> norm_num [sgn]
      have hn := neg_abs_le (fourier f s * chi s x)
      rw [abs_mul,he,mul_one] at hn
      linarith
    · intro x y h
      have eq : chi s x = chi s y := prod_congr rfl (fun i hi => by rw [h i hi])
      rw [eq]
  · simp only [hs, ↓reduceIte, add_zero]
    exact const (le_refl _)

end Conical

end Balanced.Positive
