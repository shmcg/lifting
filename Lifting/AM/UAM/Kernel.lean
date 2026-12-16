/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Model
public import Lifting.AM.UAM.Soft
public import Lifting.AM.UAM.Noise
/-! Paired independent proposals with masked scores. The kernel is also a
single exponential sampler with additive logits, so its stability is controlled
by the sum of the squared variations of the two proposal scores. -/
@[expose] public section

noncomputable section
namespace UAM

variable {n c : ℕ}
variable (sco : List (Pair c) → Lab c → W n → ℝ)
variable (A B : Lab c → Bool)

def leftScore (D : W n) (h : List (Pair c)) (i : Lab c) : ℝ :=
  if A i then smooth (tau c) D (sco h i) else 2

def rightScore (D : W n) (h : List (Pair c)) (i : Lab c) : ℝ :=
  if B i then 1 - smooth (tau c) D (sco h i) else 2

def leftK (D : W n) (h : List (Pair c)) (i : Lab c) : ℝ :=
  softmax (fun t => -500 * ((c:ℝ) + 1) * leftScore sco A D h t) i

def rightK (D : W n) (h : List (Pair c)) (i : Lab c) : ℝ :=
  softmax (fun t => -500 * ((c:ℝ) + 1) * rightScore sco B D h t) i

def jointK (D : W n) (h : List (Pair c)) (ij : Pair c) : ℝ :=
  leftK sco A D h ij.1 * rightK sco B D h ij.2

lemma leftK_pos (D : W n) (h : List (Pair c)) (i : Lab c) :
    0 < leftK sco A D h i := softmax_pos _ _

lemma rightK_pos (D : W n) (h : List (Pair c)) (i : Lab c) :
    0 < rightK sco B D h i := softmax_pos _ _

lemma leftK_sum (D : W n) (h : List (Pair c)) :
    ∑ i, leftK sco A D h i = 1 := sum_softmax _

lemma rightK_sum (D : W n) (h : List (Pair c)) :
    ∑ i, rightK sco B D h i = 1 := sum_softmax _

lemma jointK_nonneg (D : W n) (h : List (Pair c)) (i : Pair c) :
    0 ≤ jointK sco A B D h i := mul_nonneg (leftK_pos sco A D h i.1).le (rightK_pos sco B D h i.2).le

lemma jointK_pos (D : W n) (h : List (Pair c)) (i : Pair c) :
    0 < jointK sco A B D h i := mul_pos (leftK_pos sco A D h i.1) (rightK_pos sco B D h i.2)

lemma jointK_sum (D : W n) (h : List (Pair c)) :
    ∑ i, jointK sco A B D h i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [jointK, ← Finset.mul_sum, rightK_sum, mul_one, leftK_sum]

private lemma rate_range (c : ℕ) : 0 < tau c ∧ tau c < 1 := by
  unfold tau
  have hc := Nat.cast_nonneg (α := ℝ) c
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

lemma jointK_bad (hs : ∀ h i E, 0 ≤ sco h i E ∧ sco h i E ≤ 1)
    (D : W n) (h : List (Pair c)) (w : Lab c) (ha : A w = true) (hb : B w = true) :
    (∑ ij : Pair c, if A ij.1 = true ∧ B ij.2 = true ∧
          smooth (tau c) D (sco h ij.1) ≤ smooth (tau c) D (sco h w) + 0.04 ∧
          1 - smooth (tau c) D (sco h ij.2) ≤ 1 - smooth (tau c) D (sco h w) + 0.04
        then 0 else jointK sco A B D h ij) ≤
      2 * (2:ℝ)^c * Real.exp (-20 * ((c:ℝ)+1)) := by
  let eps := Real.exp (-20 * ((c:ℝ) + 1))
  have hw := smooth_bound (rate_range c).1.le (rate_range c).2.le D _ (hs h w)
  have he : 0 ≤ eps := (Real.exp_pos _).le
  calc
    _ ≤ ∑ ij : Pair c, (eps * rightK sco B D h ij.2 + leftK sco A D h ij.1 * eps) := by
      apply Finset.sum_le_sum
      intro ij _
      have lp := (leftK_pos sco A D h ij.1).le
      have rp := (rightK_pos sco B D h ij.2).le
      split
      · exact add_nonneg (mul_nonneg he rp) (mul_nonneg lp he)
      · next hbad =>
        unfold jointK
        have heither :
            leftScore sco A D h w + 0.04 ≤ leftScore sco A D h ij.1 ∨
            rightScore sco B D h w + 0.04 ≤ rightScore sco B D h ij.2 := by
          simp only [leftScore, rightScore, ha, hb, ite_true]
          by_cases hA : A ij.1 = true
          · by_cases hB : B ij.2 = true
            · simp only [hA, hB, ite_true]
              by_contra! bad
              exact hbad ⟨hA, hB, bad.1.le, bad.2.le⟩
            · right
              rw [ite_eq_right hB]
              linarith [hw.1]
          · left
            rw [ite_eq_right hA]
            linarith [hw.2]
        rcases heither with leftBad|rightBad
        · have badL : leftK sco A D h ij.1 ≤ eps :=
            softmax_bad _ (by positivity : 0 ≤ (c:ℝ) + 1) _ _ leftBad
          exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right badL rp) (mul_nonneg lp he)
        · have badR : rightK sco B D h ij.2 ≤ eps :=
            softmax_bad _ (by positivity : 0 ≤ (c:ℝ) + 1) _ _ rightBad
          exact le_add_of_nonneg_of_le (mul_nonneg he rp) (mul_le_mul_of_nonneg_left badR lp)
    _ = _ := by
      rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, rightK_sum, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      simp only [← Finset.sum_mul, leftK_sum, one_mul]
      simp only [Lab, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, eps]
      ring
def pairLogit (D : W n) (h : List (Pair c)) (ij : Pair c) : ℝ :=
  -500 * ((c:ℝ)+1) * leftScore sco A D h ij.1 +
  -500 * ((c:ℝ)+1) * rightScore sco B D h ij.2

def jointF (D : W n) (t : Fin n) (h : List (Pair c)) : ℝ :=
  ∑ ij, jointK sco A B D h ij *
    (pairLogit sco A B D h ij - pairLogit sco A B (flip D t) h ij)^2

lemma jointF_nonneg (D : W n) (t : Fin n) (h : List (Pair c)) :
    0 ≤ jointF sco A B D t h := by
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (jointK_nonneg sco A B D h ij) (sq_nonneg _)

private lemma masked_variation (D : W n) (a : Bool) (f : W n → ℝ)
    (hf : ∀ E, 0 ≤ f E ∧ f E ≤ 1) :
    (∑ t, ((if a then smooth (tau c) D f else 2) -
           (if a then smooth (tau c) (flip D t) f else 2))^2)
      ≤ 20000 * ((c:ℝ)+1) := by
  cases a
  · simp only [Bool.false_eq_true, ite_false, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0),
      Finset.sum_const_zero]
    positivity
  simp only [ite_true]
  obtain ⟨hp,hq⟩ := rate_range c
  refine (smooth_variation hp hq D f hf).trans ?_
  have hx : tau c ≤ 1/2 := by
    unfold tau
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α:=ℝ) c]
  have hid : 20000 * ((c:ℝ)+1) * tau c = 2 := by
    unfold tau
    field_simp
    ring
  rw [div_le_iff₀ (mul_pos hp (sub_pos.mpr hq)), ← mul_assoc, hid]
  linarith only [hx]

private lemma pairLogit_variation (hs : ∀ h i E, 0 ≤ sco h i E ∧ sco h i E ≤ 1)
    (D : W n) (h : List (Pair c)) (ij : Pair c) :
    (∑ t, (pairLogit sco A B D h ij - pairLogit sco A B (flip D t) h ij)^2)
    ≤ 10^14 * ((c:ℝ)+1)^3 := by
  let L := fun D => leftScore sco A D h ij.1
  let R := fun D => rightScore sco B D h ij.2
  let b := (c:ℝ)+1
  have hL : (∑ t, (L D - L (flip D t))^2) ≤ 20000*b :=
    masked_variation (c:=c) D (A ij.1) _ (hs h ij.1)
  have hR : (∑ t, (R D - R (flip D t))^2) ≤ 20000*b := by
    have hrev := masked_variation (c:=c) D (B ij.2) (fun E => 1 - sco h ij.2 E)
      (by intro E; constructor <;> linarith [(hs h ij.2 E).1, (hs h ij.2 E).2])
    simp only [smooth_sub, smooth_const] at hrev
    exact hrev
  calc
    _ ≤ ∑ t, (2 * (-500*b)^2 *
        ((L D - L (flip D t))^2 + (R D - R (flip D t))^2)) := by
      apply Finset.sum_le_sum
      intro t _
      change (-500*b * L D + -500*b * R D -
        (-500*b * L (flip D t) + -500*b * R (flip D t)))^2 ≤ _
      linear_combination sq_nonneg (-500*b *
        ((L D - L (flip D t)) - (R D - R (flip D t))))
    _ ≤ 2 * (-500*b)^2 * (20000*b + 20000*b) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hL hR) (by positivity)
    _ ≤ _ := by
      have hp : 0 ≤ b^3 := by unfold b; positivity
      change _ ≤ 10^14 * b^3
      linarith only [hp]

lemma jointF_sum (hs : ∀ h i E, 0 ≤ sco h i E ∧ sco h i E ≤ 1)
    (D : W n) (h : List (Pair c)) :
    ∑ t, jointF sco A B D t h ≤ 10^14 * ((c:ℝ)+1)^3 := by
  unfold jointF
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (fun ij _ => mul_le_mul_of_nonneg_left
    (pairLogit_variation sco A B hs D h ij) (jointK_nonneg sco A B D h ij))) ?_
  rw [← Finset.sum_mul, jointK_sum, one_mul]

private lemma softmax_pair {M : Type} [Fintype M] (a b : M → ℝ) (i j : M) :
    softmax a i * softmax b j =
    softmax (fun ij : M × M => a ij.1 + b ij.2) (i,j) := by
  unfold softmax
  rw [div_mul_div_comm, Fintype.sum_prod_type]
  simp only [Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]

lemma jointK_as_softmax (D : W n) (h : List (Pair c)) :
    jointK sco A B D h = softmax (pairLogit sco A B D h) := by
  funext ij
  exact softmax_pair (fun t => -500 * ((c:ℝ)+1) * leftScore sco A D h t)
    (fun t => -500 * ((c:ℝ)+1) * rightScore sco B D h t) ij.1 ij.2

lemma jointK_tri (D : W n) (t : Fin n) (h : List (Pair c)) :
    ∑ i, tri (jointK sco A B D h i) (jointK sco A B (flip D t) h i) ≤
      jointF sco A B D t h + jointF sco A B (flip D t) t h := by
  have hf : flip (flip D t) t = D := by simp [flip]
  rw [jointK_as_softmax, jointK_as_softmax]
  refine (softmax_tri_sharp _ _).trans ?_
  unfold jointF
  rw [jointK_as_softmax, jointK_as_softmax, hf, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [add_mul, sub_sq_comm]

end UAM
