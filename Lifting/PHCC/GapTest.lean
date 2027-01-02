module

public import Lifting.PHCC.Degree
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# Decoding linear measurements over the prime field

For each possible tuple of measurements the product of equality indicators
has degree at most B(p−1). Summing the products with the desired outputs
as coefficients implements any decoder, including a threshold decision.
-/

namespace PHCC

open Finset

namespace GapPoly
open scoped Classical

variable {n d : ℕ} {K ι : Type} [CommRing K] [Fintype ι]

private theorem combine (f : ι → Bits n → K) (hf : ∀ i, Deg d (f i)) (a : ι → K) :
    Deg d (fun x => ∑ i, a i * f i x) := by
  suffices ∀ s : Finset ι, Deg d (fun x => ∑ i ∈ s, a i * f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Deg.const (n := n) (0:K)).mono (Nat.zero_le d)
  | @insert i s hi ih =>
    have h := (Deg.const (a i)).mul (hf i)
    rw [zero_add] at h
    simpa only [sum_insert hi] using h.add ih

private theorem product (f : ι → Bits n → K) (hf : ∀ i, Deg d (f i)) :
    Deg (Fintype.card ι * d) (fun x => ∏ i, f i x) := by
  suffices ∀ s : Finset ι, Deg (s.card * d) (fun x => ∏ i ∈ s, f i x) by
    simpa only [card_univ] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const (n := n) (1:K)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    simpa only [prod_insert hi] using (hf i).mul ih

private theorem eq_test {p : ℕ} [Fact p.Prime] (f : Bits n → ZMod p)
    (hf : Deg 1 f) (z : ZMod p) : Deg (p-1) (fun x => 1 - (f x - z)^(p-1)) := by
  have h : Deg 1 (fun x => f x - z) := by
    simpa only [sub_eq_add_neg] using hf.add ((Deg.const (-z)).mono (Nat.zero_le 1))
  have hpow (e : ℕ) : Deg e (fun x => (f x - z)^e) := by
    induction e with
    | zero => simpa using Deg.const (n := n) (1 : ZMod p)
    | succ e ih => simpa only [pow_succ] using ih.mul h
  have hneg := (Deg.const (-1 : ZMod p)).mul (hpow (p-1))
  rw [zero_add] at hneg
  simpa only [neg_one_mul, sub_eq_add_neg] using
    ((Deg.const (1:ZMod p)).mono (Nat.zero_le (p-1))).add hneg

end GapPoly

/-- Arbitrary postprocessing of B linear forms over the prime field. -/
theorem gap_poly (p : ℕ) [Fact p.Prime] {n B : ℕ}
    (a : Fin B → Fin n → ZMod p) (g : (Fin B → ZMod p) → ZMod p) :
    Deg (B*(p-1)) (fun x : Bits n =>
      g (fun j => ∑ i, a j i * ((x i).toNat : ZMod p))) := by
  let L (j : Fin B) (x : Bits n) := ∑ i, a j i * ((x i).toNat : ZMod p)
  have hL (j : Fin B) : Deg 1 (L j) :=
    GapPoly.combine (fun i x => ((x i).toNat : ZMod p)) (fun i => Deg.var i) (a j)
  let D (z : Fin B → ZMod p) (x : Bits n) := ∏ j, (1 - (L j x - z j)^(p-1))
  have hD (z : Fin B → ZMod p) : Deg (B*(p-1)) (D z) := by
    simpa only [Fintype.card_fin] using
      GapPoly.product _ (fun j => GapPoly.eq_test (L j) (hL j) (z j))
  have h := GapPoly.combine D hD g
  convert h using 1
  funext x
  let y := fun j => L j x
  change g y = ∑ z, g z * D z x
  rw [sum_eq_single y]
  · simp [D, y, ZMod.pow_card_sub_one]
  · intro z _ hz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
    have hne : L j x - z j ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
    have hd : D z x = 0 := by
      unfold D
      apply prod_eq_zero (mem_univ j)
      rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
    rw [hd, mul_zero]
  · exact fun h => (h (mem_univ _)).elim

end PHCC

/-!
# A one-sided guard for a short Hamming-weight tail

Each coordinate chooses a bucket and an independent zero-one coefficient.
Count the buckets with nonzero sum in the prime field. A single input bit
can change this count by at most one. To bound false acceptance we track
two to the negative of this count, averaging one coordinate at a time.
-/

namespace PHCC
namespace GapTest
open Finset

private abbrev Draw (B : ℕ) := Fin B × Bool
private abbrev Seed (B n : ℕ) := Fin n → Draw B

variable {n B p : ℕ} [Fact p.Prime]

private def nz (a : ZMod p) : ℕ := if a = 0 then 0 else 1

private def occupied (v : Fin B → ZMod p) : ℕ := ∑ j, nz (v j)

private noncomputable def potential (v : Fin B → ZMod p) : ℝ := (1/2:ℝ) ^ occupied v

private def coef (p : ℕ) (a : Draw B) (j : Fin B) : ZMod p :=
  if a.1 = j then ((a.2).toNat : ZMod p) else 0

private def state (p : ℕ) (w : Seed B n) (x : Bits n) (j : Fin B) : ZMod p :=
  ∑ i, coef p (w i) j * ((x i).toNat : ZMod p)

private def step (v : Fin B → ZMod p) (a : Draw B) (j : Fin B) : ZMod p :=
  coef p a j + v j

private lemma step_false (v : Fin B → ZMod p) (j : Fin B) : step v (j, false) = v := by
  funext i
  simp [step, coef]

private lemma occupied_le (v : Fin B → ZMod p) : occupied v ≤ B := by
  have h : ∀ i, nz (v i) ≤ 1 := by intro i; unfold nz; split <;> omega
  simpa [occupied] using sum_le_sum (s := univ) fun i _ => h i

private lemma occupied_step (v : Fin B → ZMod p) (a : Draw B) :
    occupied (step v a) + nz (v a.1) = occupied v + nz (step v a a.1) := by
  have h : ∑ i ∈ univ.erase a.1, nz (step v a i) = ∑ i ∈ univ.erase a.1, nz (v i) := by
    refine sum_congr rfl fun i hi => ?_
    have hne := (mem_erase.mp hi).1
    simp [step, coef, Ne.symm hne]
  unfold occupied
  rw [← sum_erase_add _ _ (mem_univ a.1), h, ← sum_erase_add univ (fun i => nz (v i))
    (mem_univ a.1)]
  omega

private lemma occupied_step_bounds (v : Fin B → ZMod p) (a : Draw B) :
    occupied (step v a) ≤ occupied v + 1 ∧ occupied v ≤ occupied (step v a) + 1 := by
  have h := occupied_step v a
  unfold nz at h
  split at h <;> split at h <;> omega

private lemma occupied_rise (v : Fin B → ZMod p) (j : Fin B) (hz : v j = 0) :
    occupied (step v (j,true)) = occupied v + 1 := by
  have h := occupied_step v (j,true)
  have h1 : step v (j,true) j = 1 := by simp [step, coef, hz]
  simpa only [hz, h1, nz, ite_true, one_ne_zero, ite_false, add_zero] using h

private lemma potential_pair (v : Fin B → ZMod p) (j : Fin B) :
    ∑ c : Bool, potential (step v (j,c)) ≤
      (3/2 + (3/2:ℝ) * nz (v j)) * potential v := by
  rw [Fintype.sum_bool, step_false]
  by_cases h : v j = 0
  · unfold potential
    rw [occupied_rise v j h, pow_succ]
    simp only [nz,h,ite_true,Nat.cast_zero]
    linarith
  · have hle := (occupied_step_bounds v (j,true)).2
    have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hle
    rw [pow_succ] at hpow
    unfold potential
    simp only [nz,ite_eq_right h,Nat.cast_one]
    linarith

/-- Drift below the cutoff, and a uniform additive bound above it. -/
private lemma potential_step (v : Fin B → ZMod p) {r : ℕ} (hr : 8*r ≤ B) :
    (∑ a : Draw B, potential (step v a)) ≤
      (Fintype.card (Draw B) : ℝ) * ((7/8) * potential v + 2 * (1/2:ℝ)^r) := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum (fun j _ => potential_pair v j)).trans ?_
  have hsum : ∑ j, (3/2 + (3/2:ℝ) * nz (v j)) * potential v =
      (B * (3/2:ℝ) + 3/2 * (occupied v : ℝ)) * potential v := by
    rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, occupied, Nat.cast_sum]
  rw [hsum]
  simp only [Draw, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat]
  have hpot : 0 ≤ potential v := by unfold potential; positivity
  have hB : 0 ≤ (B:ℝ) := Nat.cast_nonneg _
  have ht : 0 ≤ (1/2:ℝ)^r := by positivity
  by_cases h : occupied v ≤ r
  · have hle : 8 * (occupied v : ℝ) ≤ B := by exact_mod_cast (show 8*occupied v ≤ B by omega)
    linarith only [mul_le_mul_of_nonneg_right hle hpot,
      mul_nonneg hB hpot, mul_nonneg hB ht]
  · have hle : (occupied v : ℝ) ≤ B := by exact_mod_cast occupied_le v
    have hsmall : potential v ≤ (1/2:ℝ)^r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : r ≤ occupied v)
    linarith only [mul_le_mul_of_nonneg_right hle hpot, mul_le_mul_of_nonneg_left hsmall hB,
      mul_nonneg hB hpot, mul_nonneg hB ht]

private abbrev cons (a : Draw B) (w : Seed B n) : Seed B (n+1) :=
  Fin.cons (α := fun _ => Draw B) a w

private lemma seed_sum (g : Seed B (n+1) → ℝ) :
    ∑ w, g w = ∑ w : Seed B n, ∑ a : Draw B, g (cons a w) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => Draw B)).sum_comp g,
    Fintype.sum_prod_type, sum_comm]
  rfl

private lemma seed_card :
    (Fintype.card (Seed B (n+1)) : ℝ) =
      (Fintype.card (Draw B) : ℝ) * Fintype.card (Seed B n) := by
  simp only [Seed, Fintype.card_fun, Fintype.card_fin, Nat.pow_succ', Nat.cast_mul]

private lemma state_cons (p : ℕ) [Fact p.Prime] (a : Draw B) (w : Seed B n) (x : Bits (n+1)) :
    state p (cons a w) x =
      if x 0 then step (state p w (fun i => x i.succ)) a
      else state p w (fun i => x i.succ) := by
  funext j
  unfold state
  rw [Fin.sum_univ_succ]
  cases hx : x 0 <;> simp [cons, step]

private lemma occupancy_bound (p : ℕ) [Fact p.Prime] (x : Bits n) (w : Seed B n) :
    occupied (state p w x) ≤ ∑ i, (x i).toNat := by
  induction n with
  | zero => simp [state, occupied, nz]
  | succ n ih =>
    obtain ⟨⟨a,w'⟩,rfl⟩ := (Fin.consEquiv (n := n) (fun _ => Draw B)).surjective w
    change occupied (state p (cons a w') x) ≤ _
    rw [state_cons, Fin.sum_univ_succ]
    have h := ih (fun i => x i.succ) w'
    cases hx : x 0 with
    | false => simpa using h
    | true =>
      have hle := (occupied_step_bounds (state p w' (fun i => x i.succ)) a).1
      simp only [ite_true, Bool.toNat_true]
      omega

/-- Unnormalized first moment over the full finite random seed. -/
private lemma potential_sum (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 8*r ≤ B) (x : Bits n) :
    (∑ w : Seed B n, potential (state p w x)) ≤
      (Fintype.card (Seed B n) : ℝ) *
        ((7/8:ℝ)^(∑ i, (x i).toNat) + 16 * (1/2:ℝ)^r) := by
  induction n with
  | zero =>
    simp [state, potential, occupied, nz, Seed]
  | succ n ih =>
    rw [seed_sum, seed_card, Fin.sum_univ_succ, mul_assoc]
    have hh := ih (fun i => x i.succ)
    cases hx : x 0 with
    | false =>
      simp only [state_cons, hx, Bool.false_eq_true, ite_false, Bool.toNat_false,
        zero_add, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    | true =>
      simp only [state_cons, hx, ite_true, Bool.toNat_true]
      refine (sum_le_sum (fun w _ => potential_step (state p w (fun i => x i.succ)) hr)).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, pow_add, pow_one]
      linarith only [hh]

private lemma decay (q N : ℕ) (hq : 1 ≤ q) (hN : 64*q ≤ N) :
    (7/8:ℝ)^N + 16 * (1/2:ℝ)^(8*q) ≤ (1/2:ℝ)^q := by
  have h₁ : (7/8:ℝ)^N ≤ (1/2:ℝ)^(8*q) := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)
      (by omega : 8*(8*q) ≤ N)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have h₂ : (1/2:ℝ)^(8*q) ≤ (1/2:ℝ)^(q+7) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_add] at h₂
  linarith only [h₁, h₂, show 0 ≤ (1/2:ℝ)^q by positivity]

private lemma few_nonzero (p : ℕ) [Fact p.Prime] {t k : ℕ} (ht : 1 ≤ t) (x : Bits n)
    (hx : 64*(t+k) ≤ ∑ i, (x i).toNat) :
    2^k * (∑ w : Seed (64*(t+k)) n, if occupied (state p w x) < t then 1 else 0)
      ≤ Fintype.card (Seed (64*(t+k)) n) := by
  let B := 64*(t+k)
  let bad (w : Seed B n) : ℕ := if occupied (state p w x) < t then 1 else 0
  let N := Fintype.card (Seed B n)
  have hp : (1/2:ℝ)^t * ↑(∑ w, bad w) ≤ (N:ℝ) * (1/2:ℝ)^(t+k) := by
    have h₁ := potential_sum p (B := B) (by unfold B; omega : 8*(8*(t+k)) ≤ B) x
    have h₂ := mul_le_mul_of_nonneg_left (decay (t+k) _ (by omega) hx)
      (Nat.cast_nonneg (α := ℝ) N)
    refine le_trans ?_ (h₁.trans h₂)
    rw [Nat.cast_sum, mul_sum]
    refine sum_le_sum fun w _ => ?_
    unfold bad
    split
    · rename_i h
      rw [Nat.cast_one, mul_one]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
    · rw [Nat.cast_zero, mul_zero]
      unfold potential
      positivity
  have heq : (1/2:ℝ)^(t+k) * 2^k = (1/2:ℝ)^t := by
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  have hfinal : (2:ℝ)^k * ↑(∑ w, bad w) ≤ N := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (1/2:ℝ)^(t+k))).mp
    rw [← mul_assoc, heq, mul_comm _ (N:ℝ)]
    exact hp
  change 2^k * (∑ w, bad w) ≤ N
  exact_mod_cast hfinal

end GapTest

open GapTest in
/-- The guard always accepts weights below t and rejects weights at least
64(t+k) with pointwise failure probability at most 2^(-k). -/
theorem tail_guard (p : ℕ) [Fact p.Prime] (n t k : ℕ) (ht : 1 ≤ t) (hk : 1 ≤ k) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, Deg (64*p^2*(t+k)) (P w)) ∧
      (∀ x : Bits n, (∑ i, (x i).toNat) < t → ∀ w, P w x = 1) ∧
      ∀ x : Bits n, 64*(t+k) ≤ (∑ i, (x i).toNat) →
        2^k * (∑ w, if P w x = 0 then 0 else 1) ≤ Fintype.card Ω := by
  let B := 64*(t+k)
  have hB : 0 < B := Nat.mul_pos (by decide) (Nat.add_pos_right t hk)
  let : NeZero B := ⟨hB.ne'⟩
  let g (v : Fin B → ZMod p) : ZMod p := if occupied v < t then 1 else 0
  let P (w : Seed B n) (x : Bits n) := g (state p w x)
  refine ⟨Seed B n, inferInstance, inferInstance, P, ?_, ?_, ?_⟩
  · intro w
    refine Deg.mono ?_ (gap_poly p (fun j i => coef p (w i) j) g)
    have hpow : p-1 ≤ p^2 := (Nat.sub_le p 1).trans (Nat.le_self_pow (by decide) p)
    exact (Nat.mul_le_mul_left B hpow).trans (by unfold B; rw [Nat.mul_right_comm])
  · intro x hx w
    exact ite_eq_left ((occupancy_bound p x w).trans_lt hx)
  · intro x hx
    refine le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)) (few_nonzero p ht x hx)
    intro w _
    by_cases h : occupied (state p w x) < t <;> simp [P, g, h]

end PHCC
