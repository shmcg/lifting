module

public import Lifting.PHCC.Degree

@[expose] public section

/-!
# Random binary masks for linear tests

Keep a single rectangular array of random bits, including any unused rows
and columns. For each nonzero input, flipping one bit in the next row pairs
the arrays that passed the previous tests. At most one array in each pair
passes the new test.
-/

namespace PHCC

open Finset

private theorem prefix_masks {ι K : Type} [Fintype ι] [Field K] [DecidableEq K]
    {s W k : ℕ} (e : ι ↪ Fin W) (hk : k ≤ s) (x : ι → K) (hx : ¬ ∀ i, x i = 0) :
    2^k * (∑ w : Fin s → Fin W → Bool,
      if (∀ j : Fin s, j.val < k → (∑ i, (w j (e i)).toNat * x i) = 0)
        then 1 else 0) ≤ Fintype.card (Fin s → Fin W → Bool) := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp hx
  let dot (w : Fin s → Fin W → Bool) (j : Fin s) :=
    ∑ a, (w j (e a)).toNat * x a
  let pass (t : ℕ) (w : Fin s → Fin W → Bool) :=
    ∀ j : Fin s, j.val < t → dot w j = 0
  let z (t : ℕ) (w : Fin s → Fin W → Bool) := if pass t w then 1 else (0:ℕ)
  change 2^k * (∑ w, z k w) ≤ _
  induction k with
  | zero => simp [z, pass]
  | succ k ih =>
    let r : Fin s := ⟨k, hk⟩
    let flip (w : Fin s → Fin W → Bool) (j : Fin s) (a : Fin W) :=
      if j = r ∧ a = e i then !(w j a) else w j a
    have hinv : Function.Involutive flip := by
      intro w
      funext j a
      by_cases h : j = r ∧ a = e i <;> simp [flip, h]
    let T := hinv.toPerm flip
    have diff (w : Fin s → Fin W → Bool) : dot w r ≠ dot (T w) r := by
      change dot w r ≠ dot (flip w) r
      apply sub_ne_zero.mp
      unfold dot
      rw [← sum_sub_distrib, sum_eq_single i]
      · cases h : w r (e i) <;> simp [flip, h, hi]
      · intro a _ ha
        simp [flip, ha]
      · simp
    have pair (w : Fin s → Fin W → Bool) : z (k+1) (T w) + z (k+1) w ≤ z k w := by
      have left : pass (k+1) (T w) → pass k w := by
        intro h j hj
        have hjr : j ≠ r := fun h => (by subst j; exact (Nat.lt_irrefl k) hj)
        have he : dot (T w) j = dot w j := by
          change dot (flip w) j = dot w j
          simp [dot, flip, hjr]
        exact he ▸ h j (by omega)
      have right : pass (k+1) w → pass k w := fun h j hj => h j (by omega)
      by_cases h : pass (k+1) w
      · have h' : ¬ pass (k+1) (T w) := fun ht =>
          diff w ((h r (Nat.lt_succ_self k)).trans (ht r (Nat.lt_succ_self k)).symm)
        simp [z, h, h', right h]
      · by_cases ht : pass (k+1) (T w)
        · simp [z, h, ht, left ht]
        · simp [z, h, ht]
    have hsum := sum_le_sum (s := univ) fun w _ => pair w
    rw [sum_add_distrib, Equiv.sum_comp T (z (k+1)), ← two_mul] at hsum
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hsum).trans (ih (by omega))

/-- A uniform s-by-W array provides k binary masks on any set of at most W
coordinates. A fixed nonzero vector passes every test with probability at most
two to the power minus k. The zero vector never contributes to the error. -/
theorem mask_bad {ι K : Type} [Fintype ι] [Field K] [DecidableEq K]
    {s W k : ℕ} (hw : Fintype.card ι ≤ W) (hk : k ≤ s) :
    ∃ mask : (Fin s → Fin W → Bool) → Fin k → ι → K,
      (∀ w j i, mask w j i = 0 ∨ mask w j i = 1) ∧
      ∀ x : ι → K, 2^k * (∑ w,
        if ((∀ j, (∑ i, mask w j i * x i) = 0) ∧ ¬ ∀ i, x i = 0) then 1 else 0)
          ≤ Fintype.card (Fin s → Fin W → Bool) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hw : Fintype.card ι ≤ Fintype.card (Fin W))
  refine ⟨fun w j i => ((w (Fin.castLE hk j) (e i)).toNat : K), ?_, ?_⟩
  · intro w j i
    cases h : w (Fin.castLE hk j) (e i) <;> simp [h]
  · intro x
    by_cases hx : ∀ i, x i = 0
    · simp [hx]
    refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) (prefix_masks e hk x hx)
    intro w _
    split
    · rename_i h
      have hp (j : Fin s) (hj : j.val < k) : (∑ i, (w j (e i)).toNat * x i) = 0 :=
        h.1 ⟨j.val, hj⟩
      rw [ite_eq_left hp]
    · exact Nat.zero_le _

end PHCC

/-!
# Pointwise probabilistic degree of ordinary circuits

The same finite array of random bits is used at every gate. An AND test
is evaluated against the true values of its children in the error analysis.
This allows a union bound without any independence assumption between gates.
-/

namespace PHCC
namespace QueryDegree
open scoped Classical

variable {n : ℕ} {K ι Ω : Type} [Field K] [Fintype ι] [Fintype Ω]

lemma deg_minus {d : ℕ} {f : Bits n → K} (h : Deg d f) :
    Deg d (fun x => 1 - f x) := by
  have hneg := Deg.mul (Deg.const (-1 : K)) h
  rw [zero_add] at hneg
  simpa only [neg_one_mul, sub_eq_add_neg] using
    Deg.add (Deg.mono (Nat.zero_le d) (Deg.const 1)) hneg

private lemma deg_linear {d : ℕ} {f : ι → Bits n → K}
    (h : ∀ i, Deg d (f i)) (t : ι → K) :
    Deg d (fun x => ∑ i, t i * f i x) := by
  suffices ∀ s : Finset ι, Deg d (fun x => ∑ i ∈ s, t i * f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Deg.mono (Nat.zero_le d) (Deg.const (n := n) (0 : K))
  | @insert i s hi ih =>
    have hx := Deg.mul (Deg.const (t i)) (h i)
    rw [zero_add] at hx
    simpa only [Finset.sum_insert hi] using Deg.add hx ih

private lemma deg_product {d : ℕ} {f : ι → Bits n → K}
    (h : ∀ i, Deg d (f i)) :
    Deg (d * Fintype.card ι) (fun x => ∏ i, f i x) := by
  suffices ∀ s : Finset ι, Deg (d * s.card) (fun x => ∏ i ∈ s, f i x) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Deg.const (n := n) (1 : K)
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi, Nat.mul_succ, Finset.prod_insert hi]
    rw [Nat.add_comm]
    exact Deg.mul (h i) ih

private lemma deg_power {d : ℕ} {f : Bits n → K} (h : Deg d f) (e : ℕ) :
    Deg (d * e) (fun x => (f x)^e) := by
  induction e with
  | zero => simpa using Deg.const (n := n) (1 : K)
  | succ e ih =>
    simp only [Nat.mul_succ, pow_succ]
    exact Deg.mul ih h

variable [DecidableEq K]

private theorem one_test (p : ℕ) [Fact p.Prime] [CharP K p] (a : K)
    (ha : frobenius K p a = a) : 1 - a ^ (p-1) = if a = 0 then 1 else 0 := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  by_cases hz : a = 0
  · rw [ite_eq_left hz,hz,zero_pow (by omega : p-1 ≠ 0),sub_zero]
  · have he : a ^ (p-1) = 1 := by
      apply mul_right_cancel₀ hz
      rw [pow_sub_one_mul (by omega : p ≠ 0),one_mul,← frobenius_def]
      exact ha
    rw [ite_eq_right hz,he,sub_self]

private theorem mod_test (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) :
    1 - (n : K) ^ (p-1) = ((decide (n % p = 0)).toNat : K) := by
  rw [one_test p _ (map_natCast (frobenius K p) n)]
  simp only [CharP.cast_eq_zero_iff K p n]
  by_cases h : p ∣ n
  · simp [h,Nat.mod_eq_zero_of_dvd h]
  · simp [h,mt Nat.dvd_of_mod_eq_zero h]

noncomputable def miss (v : K) (t : Bool) : ℕ :=
  if v = (t.toNat : K) then 0 else 1

private theorem union_errors (k b : ℕ)
    (hw : Fintype.card ι ≤ 2^b) (A : ι → Ω → K) (f : ι → Bool)
    (he : ∀ i, 2^(k+b+1) * (∑ w, miss (A i w) (f i)) ≤ Fintype.card Ω)
    (bad : Ω → ℕ) (hb : 2^(k+1) * (∑ w, bad w) ≤ Fintype.card Ω)
    (B : Ω → K) (g : Bool)
    (hok : ∀ w, (∀ i, A i w = ((f i).toNat : K)) →
      bad w = 0 → B w = (g.toNat : K)) :
    2^k * (∑ w, miss (B w) g) ≤ Fintype.card Ω := by
  let e (i : ι) (w : Ω) := miss (A i w) (f i)
  have point (w : Ω) : miss (B w) g ≤ bad w + ∑ i, e i w := by
    by_cases hs : (∀ i, A i w = ((f i).toNat : K))
    · by_cases hz : bad w = 0
      · simp [miss, hok w hs hz]
      · unfold miss; split <;> omega
    · obtain ⟨i, hi⟩ := not_forall.mp hs
      have h₀ : e i w = 1 := by simp [e, miss, hi]
      have h₁ : e i w ≤ ∑ j, e j w :=
        Finset.single_le_sum (f := fun j => e j w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      unfold miss; split <;> omega
  have hu : 2^(k+1) * (∑ i, ∑ w, e i w) ≤ Fintype.card Ω := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
    rw [← mul_assoc, ← Nat.pow_add, show b+(k+1)=k+b+1 by omega, Finset.mul_sum]
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at ht
    exact ht.trans (Nat.mul_le_mul_right _ hw)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun w _ => point w)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hh
  have hmm := Nat.mul_le_mul_left (2^k) hh
  rw [Nat.pow_succ, mul_comm _ 2, mul_assoc] at hb hu
  rw [mul_add] at hmm
  omega

theorem mod_gate (p : ℕ) [Fact p.Prime] [CharP K p]
    (k b R : ℕ) (hw : Fintype.card ι ≤ 2^b) (A : ι → Ω → Bits n → K)
    (f : ι → Bits n → Bool) (hr : ∀ i w, Deg R (A i w))
    (he : ∀ i z, 2^(k+b+1) * (∑ w, miss (A i w z) (f i z)) ≤ Fintype.card Ω) :
    ∃ B : Ω → Bits n → K, (∀ w, Deg (R * (p-1)) (B w)) ∧
      ∀ z, 2^k * (∑ w, miss (B w z) (decide ((∑ i, (f i z).toNat) % p = 0)))
        ≤ Fintype.card Ω := by
  let B (w : Ω) (z : Bits n) := 1 - (∑ i, (1:K) * A i w z)^(p-1)
  refine ⟨B, fun w => ?_, fun z => ?_⟩
  · exact deg_minus (deg_power (deg_linear (fun i => hr i w) (fun _ => 1)) _)
  · refine union_errors k b hw (fun i w => A i w z) (fun i => f i z)
      (fun i => he i z) (fun _ => 0) (by simp) (fun w => B w z) _ ?_
    intro w good _
    have hh := mod_test (K := K) p (∑ i, (f i z).toNat)
    simpa only [B, one_mul, good, Nat.cast_sum] using hh

theorem and_gate (p : ℕ) [Fact p.Prime] [CharP K p]
    (k b R : ℕ) (hw : Fintype.card ι ≤ 2^b) (A : ι → Ω → Bits n → K)
    (f : ι → Bits n → Bool) (hr : ∀ i w, Deg R (A i w))
    (he : ∀ i z, 2^(k+b+1) * (∑ w, miss (A i w z) (f i z)) ≤ Fintype.card Ω)
    (t : Ω → Fin (k+1) → ι → K) (ht : ∀ w j i, t w j i = 0 ∨ t w j i = 1)
    (hbad : ∀ x : ι → K, 2^(k+1) * (∑ w, if ((∀ j, (∑ i, t w j i * x i) = 0) ∧
        ¬ ∀ i, x i = 0) then 1 else 0) ≤ Fintype.card Ω) :
    ∃ B : Ω → Bits n → K, (∀ w, Deg (R * (p-1) * (k+1)) (B w)) ∧
      ∀ z, 2^k * (∑ w, miss (B w z) (decide (∀ i, f i z = true)))
        ≤ Fintype.card Ω := by
  let V (z : Bits n) (i : ι) := 1 - ((f i z).toNat : K)
  let S (w : Ω) (j : Fin (k+1)) (z : Bits n) := ∑ i, t w j i * (1 - A i w z)
  let T (w : Ω) (j : Fin (k+1)) (z : Bits n) := 1 - (S w j z)^(p-1)
  let B (w : Ω) (z : Bits n) := ∏ j, T w j z
  refine ⟨B, fun w => ?_, fun z => ?_⟩
  · have hd (j : Fin (k+1)) : Deg (R * (p-1)) (T w j) :=
      deg_minus (deg_power (deg_linear (fun i => deg_minus (hr i w)) (t w j)) _)
    simpa only [Fintype.card_fin] using deg_product hd
  · refine union_errors k b hw (fun i w => A i w z) (fun i => f i z)
      (fun i => he i z) _ (hbad (V z)) (fun w => B w z) _ ?_
    intro w good hcost
    have htst (j : Fin (k+1)) : T w j z =
        if (∑ i, t w j i * V z i) = 0 then 1 else 0 := by
      have hfr : frobenius K p (∑ i, t w j i * V z i) = (∑ i, t w j i * V z i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rcases ht w j i with h|h <;> simp [h, V]
      simpa only [T, S, good, V] using one_test p _ hfr
    by_cases h : ∀ i, f i z = true
    · have hv (i : ι) : V z i = 0 := by simp [V,h]
      simp [B,htst,hv,h]
    · have hv : ¬ ∀ i, V z i = 0 := by
        intro hz
        apply h
        intro i
        have hh := hz i
        cases hh' : f i z <;> simp [V,hh'] at hh ⊢
      have hfail : ¬ ∀ j, (∑ i, t w j i * V z i) = 0 := by
        intro hh
        simp [hv,hh] at hcost
      obtain ⟨j,hj⟩ := not_forall.mp hfail
      have hz : T w j z = 0 := by simp [htst,hj]
      unfold B
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz]
      simp [h]

abbrev Seed (s b : ℕ) := Fin s → Fin (2^b) → Bool

private theorem sim_aux (p : ℕ) [Fact p.Prime] [CharP K p] (b d k s : ℕ)
    {f : Bits n → Bool} (hf : QC p (2^b) d f) (hs : k + d*(b+1) + 1 ≤ s) :
    ∃ A : Seed s b → Bits n → K,
      (∀ w, Deg (((p-1)*s)^d) (A w)) ∧
      ∀ z, 2^k * (∑ w, miss (A w z) (f z)) ≤ Fintype.card (Seed s b) := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hspos : 0 < s := by omega
  have hbase : 0 < (p-1)*s := Nat.mul_pos (by omega) hspos
  induction hf generalizing k with
  | input d i =>
    exact ⟨fun _ z => ((z i).toNat : K),
      fun _ => Deg.mono (Nat.one_le_pow _ _ hbase) (Deg.var i), by simp [miss]⟩
  | const d c =>
    exact ⟨fun _ _ => (c.toNat : K),
      fun _ => Deg.mono (Nat.zero_le _) (Deg.const _), by simp [miss]⟩
  | @neg d f _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A, hr, he⟩ := ih k (by omega)
    refine ⟨fun w z => 1 - A w z,
      fun w => Deg.mono (Nat.pow_le_pow_right hbase (Nat.le_succ d)) (deg_minus (hr w)), ?_⟩
    intro z
    refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)).trans (he z)
    intro w _
    unfold miss
    by_cases hh : A w z = ((f z).toNat : K)
    · cases h' : f z <;> simp [hh, h']
    · rw [ite_eq_right hh]; split <;> omega
  | @pad d f _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A, hr, he⟩ := ih k (by omega)
    exact ⟨A, fun w => Deg.mono (Nat.pow_le_pow_right hbase (Nat.le_succ d)) (hr w), he⟩
  | @modp d ι _ hw _ f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using fun i => ih i (k+b+1) (by omega)
    obtain ⟨B, hB, eB⟩ := mod_gate p k b _ hw A f hr he
    refine ⟨B, fun w => Deg.mono ?_ (hB w), eB⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ hspos
  | @conj d ι _ hw f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using fun i => ih i (k+b+1) (by omega)
    obtain ⟨t, ht, hbad⟩ := mask_bad (K := K) hw (by omega : k+1 ≤ s)
    obtain ⟨B, hB, eB⟩ := and_gate p k b _ hw A f hr he t ht hbad
    refine ⟨B, fun w => Deg.mono ?_ (hB w), eB⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

end QueryDegree

open Filter

/-- Finite, pointwise Razborov–Smolensky simulation over the prime field.
The width bound is 2^b and the error bound is 2^(-k). -/
theorem qc_degree {p n b d : ℕ} (hp : p.Prime) (k : ℕ) {f : Bits n → Bool}
    (hf : QC p (2^b) d f) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, Deg (((p-1)*(k+d*(b+1)+1))^d) (P w)) ∧
      ∀ z, 2^k * (∑ w, if P w z = ((f z).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hA, he⟩ := QueryDegree.sim_aux (K := ZMod p) p b d k _ hf le_rfl
  exact ⟨QueryDegree.Seed (k+d*(b+1)+1) b, inferInstance, inferInstance, A, hA, he⟩

/-- A constant-depth, quasipolynomial-size ordinary circuit family with MOD p
gates has polylogarithmic pointwise probabilistic degree in characteristic p. -/
theorem qc_to_pldegree {p : ℕ} (hp : p.Prime) (F : ℕ → ℕ → Bool)
    (b : ℕ → ℕ) (hb : PL b) (d : ℕ)
    (hc : ∀ᶠ n in atTop, QC p (2^(b n)) d (queryLift (F n) n)) :
    PLDegree p F := by
  have hdeg : PL (fun n => ((p-1)*(2+d*(b n+1)+1))^d) :=
    ((PL.const (p-1)).mul (((PL.const 2).add
      ((PL.const d).mul (hb.add (PL.const 1)))).add (PL.const 1))).pow d
  refine ⟨_, hdeg, ?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := qc_degree hp 2 hn
  exact ⟨Ω, hΩ, hne, P, hP, fun z =>
    (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans (he z)⟩

end PHCC
