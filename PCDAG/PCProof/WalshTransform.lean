import PCProof.PotentialWalsh
import PCProof.Basic

/-! Walsh transform and Parseval's identity with counting measure. -/

namespace PCL
noncomputable section
open Finset
private theorem parsevalGeneral {V : Type} [DecidableEq V] [Fintype V] (χ : V → V → ℚ)
    (ho : ∀ x y : V, (∑ w, χ w x * χ w y) = if x = y then (Fintype.card V : ℚ) else 0)
    (f : V → ℚ) :
    (∑ w, (∑ x, f x * χ w x)^2) = (Fintype.card V : ℚ) * ∑ x, (f x)^2 := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  have he (y : V) :
      (∑ w, f y * χ w y * (f x * χ w x)) = f x * f y * (∑ w, χ w x * χ w y) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    ac_rfl
  simp_rw [he, ho]
  simp [mul_ite, mul_comm]

namespace Walsh

variable {n : ℕ}

lemma sign_sum (a b : Bit) : TS.sign (a+b) = TS.sign a * TS.sign b := by
  by_cases hb : b = 0
  · simp [hb, TS.sign]
  · rw [TS.sign_shift a b hb]
    simp [TS.sign,hb]

lemma pair_add_left (x y w : V n) : pair (x+y) w = pair x w + pair y w := by
  simp only [pair, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
  ac_rfl

lemma pair_add_right (x y w : V n) : pair w (x+y) = pair w x + pair w y := by
  simp only [pair, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]
  ac_rfl

lemma pair_nonzero {x : V n} (hx : x ≠ 0) : ∃ b, pair x b ≠ 0 := by
  by_contra! hp
  apply hx
  apply Prod.ext
  · funext i
    simpa [pair,dot,unit,mul_ite] using hp (unit i,0)
  · funext i
    simpa [pair,dot,unit,mul_ite] using hp (0,unit i)

theorem orthogonal (x y : V n) :
    (∑ w, TS.sign (pair x w) * TS.sign (pair y w)) =
    if x = y then (Fintype.card (V n) : ℚ) else 0 := by
  simp_rw [←sign_sum, ←pair_add_left]
  by_cases he : x = y
  · subst y
    rw [V_add_self]
    simp [pair,dot,TS.sign]
  · rw [if_neg he]
    have hne : x + y ≠ 0 := by
      intro heq
      apply he
      calc
        x = (x + y) + y := by rw [add_assoc,V_add_self,add_zero]
        _ = y := by rw [heq,zero_add]
    obtain ⟨b,hb⟩ := pair_nonzero hne
    have h : ∑ w, TS.sign (pair (x+y) w) = - ∑ w, TS.sign (pair (x+y) w) := by
      rw [←sum_neg_distrib]
      refine sum_nbij' (· + b) (· + b) (fun _ _ => mem_univ _)
        (fun _ _ => mem_univ _) (by simp [add_assoc,V_add_self])
        (by simp [add_assoc,V_add_self]) ?_
      intro w _
      rw [pair_add_right, TS.sign_shift _ _ hb, neg_neg]
    linarith

lemma parseval (f : V n → ℚ) :
    (∑ w, walsh f w ^ 2) = (Fintype.card (V n) : ℚ) * ∑ x, f x^2 :=
  parsevalGeneral (fun w x => TS.sign (pair x w)) orthogonal f

lemma dot_rshift (x w : W n) (c : Bool) : dot (rshift c x) w = dot x (shift c w) := by
  simp only [dot, rshift, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hj : gap c ≤ j.val
  · let l : Fin n := ⟨j.val-gap c, by omega⟩
    rw [sum_eq_single_of_mem l (mem_univ _)]
    · simp [shift,unit,hj,l]
    · intro i _ hne
      simp [shift,unit,hj,show i ≠ (⟨j.val-gap c,by omega⟩ : Fin n) from hne]
  · simp [shift,hj]

lemma dot_add_left (x y z : W n) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,sum_add_distrib]

lemma dot_add_right (x y z : W n) : dot x (y+z) = dot x y + dot x z := by
  simp [dot,mul_add,sum_add_distrib]

lemma adjoint_shear (x w : V n) (s c : Bool) :
    pair (move (false,s,c) x) w = pair x (shear s c w) := by
  cases s <;>
    simp only [move,shear,pair,Bool.false_eq_true,if_false,if_true,dot_add_left,dot_add_right,
               dot_rshift] <;> ac_rfl

lemma walsh_move_diff (f : V n → ℚ) (a : Act) (w : V n) :
    walsh (fun x => f x - f (move a x)) w =
      walsh f w - ∑ x, f x * TS.sign (pair (move a x) w) := by
  simp only [walsh,sub_mul,sum_sub_distrib]
  congr 1
  refine sum_nbij' (move a) (move a) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (by simp [move_invol]) (by simp [move_invol]) ?_
  intro x _
  rw [move_invol]

lemma walsh_shear (f : V n → ℚ) (s c : Bool) (w : V n) :
    walsh (fun x => f x - f (move (false,s,c) x)) w = walsh f w - walsh f (shear s c w) := by
  rw [walsh_move_diff]
  simp only [adjoint_shear, walsh]

lemma walsh_translate (f : V n → ℚ) (s c : Bool) (w : V n) :
    walsh (fun x => f x - f (move (true,s,c) x)) w =
      walsh f w - TS.sign (pair (delta s c) w) * walsh f w := by
  rw [walsh_move_diff]
  unfold walsh
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  simp only [move, if_true, pair_add_left, sign_sum]
  ac_rfl

end Walsh
end
end PCL
