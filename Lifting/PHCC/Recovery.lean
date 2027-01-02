module

public import Lifting.PHCC.Geometry
public import Lifting.PHCC.Rank
public import Lifting.PHCC.Windows

@[expose] public section

/-!
Finite periods for the classification argument in Section 4.

All intervals are inclusive. We use subtraction in Euclid's algorithm.
At each step the same trimmed interval works for the smaller pair.
-/

namespace PHCC

/-- The gap between two periods is a period. Near the right endpoint,
take the shorter step backwards first, so both steps stay in the interval. -/
private theorem period_sub {α : Type*} (F : ℕ → α) (lo hi A B : ℕ)
    (hBA : B ≤ A) (hlen : lo + (A + B) ≤ hi + 1)
    (pA : ∀ j, lo ≤ j → j + A ≤ hi → F j = F (j + A))
    (pB : ∀ j, lo ≤ j → j + B ≤ hi → F j = F (j + B)) :
    ∀ j, lo ≤ j → j + (A - B) ≤ hi → F j = F (j + (A - B)) := by
  intro j hj hj'
  by_cases h : j + A ≤ hi
  · calc
      F j = F (j + A) := pA j hj h
      _ = F (j + (A - B) + B) := by rw [show j + (A - B) + B = j + A by omega]
      _ = F (j + (A - B)) := (pB _ (by omega) (by omega)).symm
  · have hleft : lo ≤ j - B := by omega
    calc
      F j = F (j - B + B) := by rw [show j - B + B = j by omega]
      _ = F (j - B) := (pB _ hleft (by omega)).symm
      _ = F (j - B + A) := pA _ hleft (by omega)
      _ = F (j + (A - B)) := by rw [show j - B + A = j + (A - B) by omega]

/-- Two periods with coprime multipliers force their common scale as a period
when the interval contains at least the sum of the periods many positions. -/
theorem coprime_periods_of_length {α : Type*} (F : ℕ → α) (lo hi s a b : ℕ)
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hlen : lo + s * (a + b) ≤ hi + 1)
    (pa : ∀ j, lo ≤ j → j + s * a ≤ hi → F j = F (j + s * a))
    (pb : ∀ j, lo ≤ j → j + s * b ≤ hi → F j = F (j + s * b)) :
    ∀ j, lo ≤ j → j + s ≤ hi → F j = F (j + s) := by
  rw [Nat.mul_add] at hlen
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have pd := period_sub F lo hi (s * b) (s * a)
      (Nat.mul_le_mul_left s (Nat.le_of_lt hab)) (by omega) pb pa
    rw [← Nat.mul_sub] at pd
    exact coprime_periods_of_length F lo hi s a (b - a) hs ha (by omega)
      ((Nat.coprime_sub_self_right (Nat.le_of_lt hab)).mpr hc)
      (by rw [show a + (b - a) = b by omega]; omega) pa pd
  · subst b
    have h1 := (Nat.coprime_self a).mp hc
    simpa only [h1, Nat.mul_one] using pa
  · have pd := period_sub F lo hi (s * a) (s * b)
      (Nat.mul_le_mul_left s (Nat.le_of_lt hab)) hlen pa pb
    rw [← Nat.mul_sub] at pd
    exact coprime_periods_of_length F lo hi s (a - b) b hs (by omega) hb
      ((Nat.coprime_sub_self_left (Nat.le_of_lt hab)).mpr hc)
      (by rw [Nat.sub_add_cancel (Nat.le_of_lt hab)]; omega) pd pb
termination_by a + b
decreasing_by all_goals omega

/-- Scaled periods on an arbitrarily trimmed interval. -/
theorem coprime_periods {α : Type*} (F : ℕ → α) (lo hi s a b : ℕ)
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hlen : lo + s * (a + b) ≤ hi)
    (pa : ∀ j, lo ≤ j → j + s * a ≤ hi → F j = F (j + s * a))
    (pb : ∀ j, lo ≤ j → j + s * b ≤ hi → F j = F (j + s * b)) :
    ∀ j, lo ≤ j → j + s ≤ hi → F j = F (j + s) :=
  coprime_periods_of_length F lo hi s a b hs ha hb hc (by omega) pa pb

/-- A word of length at least a + b with coprime periods a, b is constant. -/
theorem constant_of_coprime_periods {α : Type*} (F : ℕ → α) (lo hi a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hlen : lo + (a + b) ≤ hi + 1)
    (pa : ∀ j, lo ≤ j → j + a ≤ hi → F j = F (j + a))
    (pb : ∀ j, lo ≤ j → j + b ≤ hi → F j = F (j + b)) :
    ∀ j, lo ≤ j → j ≤ hi → F j = F lo := by
  have p := coprime_periods_of_length F lo hi 1 a b (by decide) ha hb hc
    (by simpa only [Nat.one_mul] using hlen)
    (by simpa only [Nat.one_mul] using pa)
    (by simpa only [Nat.one_mul] using pb)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; rfl
  | succ j hj ih =>
    intro h
    exact (p j hj h).symm.trans (ih (by omega))

end PHCC

/-! Distributional recovery: one approximating matrix per shift, with error
measured on the *same* uniform set of pairs. This avoids a minimax theorem
and the need to boost a distribution of low-rank witnesses. -/

namespace PHCC
open Finset

variable {K : Type} [Field K] [DecidableEq K]

def wrong {m : ℕ} (A : Matrix (Bits m) (Bits m) K)
    (G : Bits m → Bits m → K) (w : Bits m × Bits m) : ℕ :=
  if A w.1 w.2 = G w.1 w.2 then 0 else 1

/-- A union bound for weighted sums. The support count counts changed entries. -/
theorem combine_shifts {m r b : ℕ}
    (A : Fin r → Matrix (Bits m) (Bits m) K)
    (G : Fin r → Bits m → Bits m → K) (c : Fin r → K)
    (M : Matrix (Bits m) (Bits m) K)
    (hval : ∀ x y, ∑ i, c i * G i x y = M x y)
    (herr : ∀ i, 2^(b+32) * (∑ w, wrong (A i) (G i) w) ≤
        Fintype.card (Bits m × Bits m)) (hr : r ≤ 2^b) :
    2^32 * supportCount (M - ∑ i, c i • A i) ≤ 2^(2*m) := by
  classical
  let E := M - ∑ i, c i • A i
  have hsupport : supportCount E ≤ ∑ i, ∑ w, wrong (A i) (G i) w := by
    unfold supportCount
    rw [Finset.card_filter, Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro w _
    by_cases hw : ∀ i, A i w.1 w.2 = G i w.1 w.2
    · have hz : E w.1 w.2 = 0 := by
        simp only [E,Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul,hw]
        rw [hval,sub_self]
      simp [hz]
    · push Not at hw
      obtain ⟨i,hi⟩ := hw
      have h1 : wrong (A i) (G i) w = 1 := ite_eq_right hi
      refine le_trans (b := wrong (A i) (G i) w) ?_
        (Finset.single_le_sum (fun j _ => Nat.zero_le (wrong (A j) (G j) w)) (mem_univ i))
      rw [h1]
      split <;> simp
  have hcard : Fintype.card (Bits m × Bits m) = 2^(2*m) := by
    simp [Bits,two_mul,pow_add]
  apply Nat.le_of_mul_le_mul_left (c := 2^b) _ (by positivity)
  rw [← Nat.mul_assoc, ← pow_add]
  refine (Nat.mul_le_mul_left _ hsupport).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => herr i)).trans ?_
  rw [hcard,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hr

def ApproxShifts (K : Type) [Field K] [DecidableEq K] (m s b B : ℕ)
    (F : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j ≤ hi → ∃ A : Matrix (Bits m) (Bits m) K, A.rank ≤ 2^B ∧
    2^(b+32) * (∑ w, wrong A (fun x y => ((F (j+s*bitOverlap x y)).toNat : K)) w) ≤
      Fintype.card (Bits m × Bits m)

/-- The actual short lower bound. The logarithm of the rank budget B plus
the log of the number of summands b must exceed the square root of m,
unless the profile has a short period. -/
theorem period_of_approximants [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {B b l m s a n : ℕ} {F : ℕ → Bool} (h : ApproxShifts K m s b B F (2*m) (n-2*m))
    (price : ∀ c : K, c ≠ 0 → c ≠ 1 → ∃ P, PriceRules m (kernelMat m c) P)
    (hm : m = l^2) (hl : 64 ≤ m) (hb : m+1 ≤ 2^b) (hrank : b+B ≤ l)
    (hs : s=1 ∨ s=2) (ha : m+1 ≤ p^a) : Central F n (5*m) (s*p^a) := by
  rcases window_alternative (fun j => ((F j).toNat : K)) m s (2*m) (n-2*m) p a ha with
    ⟨c,r,j,t,hc,hc',hr,hj,he⟩ | hper
  · exfalso
    have hA := fun i => h (j i) (hj i).1 (hj i).2
    choose A hA' using hA
    let G : Fin r → Bits m → Bits m → K := fun i x y =>
      ((F (j i+s*bitOverlap x y)).toNat : K)
    have hv : ∀ x y, ∑ i, t i * G i x y = kernelMat m c x y := by
      intro x y
      exact he ⟨bitOverlap x y, Nat.lt_succ_of_le (overlap_le x y)⟩
    have err := combine_shifts A G t (kernelMat m c) hv (fun i => (hA' i).2) (hr.trans hb)
    have small : (∑ i, t i • A i).rank ≤ 2^l := by
      apply (rank_sum_smul A t (2^B) (fun i => (hA' i).1)).trans
      rw [Fintype.card_fin]
      apply (Nat.mul_le_mul_right (2^B) (hr.trans hb)).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hrank
    obtain ⟨P,hp⟩ := price c hc hc'
    subst m
    exact (not_lt_of_ge small) (rigid_nat l hl hp _ err)
  · intro j hj hj'
    have hlen : s*(m+1) ≤ 3*m := by rcases hs with rfl|rfl <;> omega
    have he := hper j (by omega) (by omega)
    cases h1 : F j <;> cases h2 : F (j + s * p ^ a) <;> simp_all only
      [Bool.toNat_false,Bool.toNat_true,Nat.cast_one,Nat.cast_zero,
       zero_ne_one,one_ne_zero]
end PHCC
