module

public import Lifting.PHCC.Circuits
public import Lifting.PHCC.Rank
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Tactic.Positivity

/-! Random hashes and low-rank approximants for rectangle circuits. -/

@[expose] public section

namespace PHCC

open Finset

variable {ι Ω K : Type*} [Fintype ι] [Fintype Ω] [Field K] [DecidableEq K]

/-- Pair a mask with the mask that flips one nonzero coordinate.
At most one member of each pair can give zero. -/
private theorem masks_half [DecidableEq ι] (x : ι → K) (hx : ¬ ∀ i, x i = 0) :
    2 * (∑ a : ι → Bool, if (∑ i, (a i).toNat * x i) = 0 then 1 else 0)
      ≤ Fintype.card (ι → Bool) := by
  obtain ⟨i,hi⟩ := not_forall.mp hx
  let flip (a : ι → Bool) (j : ι) := if j = i then !(a j) else a j
  have inv : Function.Involutive flip := by
    intro a
    funext j
    by_cases hj : j = i <;> simp [flip,hj]
  let d (a : ι → Bool) := ∑ j, (a j).toNat * x j
  have diff (a : ι → Bool) : d a ≠ d (flip a) := by
    apply sub_ne_zero.mp
    unfold d
    rw [← sum_sub_distrib, sum_eq_single i]
    · cases ha : a i <;> simp [flip, ha, hi]
    · intro j _ hji
      simp [flip,hji]
    · simp
  let e := inv.toPerm flip
  let z (a : ι → Bool) := if d a = 0 then 1 else (0:ℕ)
  change 2 * (∑ a, z a) ≤ _
  rw [two_mul]
  have hpair (a : ι → Bool) : z (e a) + z a ≤ 1 := by
    have h : d a ≠ d (e a) := diff a
    by_cases hz : d a = 0
    · rw [hz] at h
      simp [z,hz,Ne.symm h]
    · simp [z,hz]; split <;> simp
  have hd := sum_le_sum (s := univ) fun a _ => hpair a
  simpa only [sum_add_distrib, Equiv.sum_comp e z, sum_const, card_univ, smul_eq_mul, mul_one] using hd

/-- Choose one mask that at least halves the currently surviving bad inputs. -/
private theorem halve_bad (f : ι → Ω → K) (B : Ω → Prop) [DecidablePred B]
    (hB : ∀ w, B w → ¬ ∀ i, f i w = 0) :
    ∃ a : ι → Bool, 2 * (∑ w, if (∑ i, (a i).toNat * f i w) = 0 ∧ B w then 1 else 0)
      ≤ (∑ w, if B w then 1 else 0) := by
  classical
  let z (a : ι → Bool) (w : Ω) :=
    if (∑ i, (a i).toNat * f i w) = 0 ∧ B w then 1 else (0:ℕ)
  have h : (∑ a, 2 * ∑ w, z a w) ≤ ∑ _a : ι → Bool, ∑ w, if B w then 1 else 0 := by
    rw [← mul_sum, sum_comm, mul_sum, sum_comm (f := fun (_ : ι → Bool) (w : Ω) =>
      if B w then (1:ℕ) else 0)]
    refine sum_le_sum fun w _ => ?_
    by_cases hw : B w
    · simpa [z,hw] using masks_half (fun i => f i w) (hB w hw)
    · simp [z,hw]
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨a,ha⟩

/-- A single collection of k binary linear tests works for the entire finite
list of inputs. Its false acceptance rate on that list is at most 2^(-k). -/
theorem exists_hash (k : ℕ) (f : ι → Ω → K) :
    ∃ t : Fin k → ι → K, (∀ j i, t j i = 0 ∨ t j i = 1) ∧
      2^k * (∑ w : Ω, if ((∀ j, (∑ i, t j i * f i w) = 0) ∧ ¬ ∀ i, f i w = 0)
        then 1 else 0) ≤ Fintype.card Ω := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => Or.inl rfl, ?_⟩
    rw [pow_zero, one_mul]
    have h : (∑ _ : Ω, (1:ℕ)) = Fintype.card Ω := by simp
    refine le_trans (sum_le_sum fun w _ => ?_) h.le
    split <;> simp
  | succ k ih =>
    obtain ⟨t,ht,he⟩ := ih
    let B (w : Ω) := (∀ j, (∑ i, t j i * f i w) = 0) ∧ ¬ ∀ i, f i w = 0
    let _ : DecidablePred B := fun w => by unfold B; infer_instance
    obtain ⟨a,ha⟩ := halve_bad f B (fun _ hw => hw.2)
    let r (i : ι) := ((a i).toNat : K)
    refine ⟨Fin.cons r t, ?_, ?_⟩
    · intro j i
      cases j using Fin.cases with
      | zero => cases h : a i <;> simp [r,h]
      | succ j => simpa using ht j i
    · rw [pow_succ, mul_assoc]
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, and_assoc]
      exact (Nat.mul_le_mul_left _ ha).trans he

end PHCC

/-!
# Distributional simulation of rectangle circuits
The parameter s is held fixed throughout the induction.  Each child uses b+1
additional bits of accuracy, and the spare d(b+1) in s covers the entire depth.
-/
namespace PHCC
open scoped Classical

private def rankBudget (s d : ℕ) := 2 ^ (s ^ (3 * (d+1)))

private theorem nextBudget {s b d k p : ℕ} (hs : k+b+p+2 ≤ s) (hp : 1 < p) :
    let R := rankBudget s d
    1 + R ≤ rankBudget s (d+1) ∧
    1 + (2^b * R)^(p-1) ≤ rankBudget s (d+1) ∧
    (1 + (2^b * (1 + R))^(p-1))^(k+1) ≤ rankBudget s (d+1) := by
  dsimp only
  let E := s ^ (3 * (d+1))
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by omega)
  have hS : 1 ≤ s := by omega
  have h₁ : 1 + rankBudget s d ≤ 2^(E+1) := by
    change 1 + 2^E ≤ _
    rw [Nat.pow_succ]
    have := Nat.one_le_pow E 2 (by decide)
    omega
  have h₂ : 2^b * (1 + rankBudget s d) ≤ 2^(b+(E+1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ h₁
  let H := (b+(E+1)) * (p-1)
  have h₃ : 1 + (2^b * (1 + rankBudget s d))^(p-1) ≤ 2^(H+1) := by
    have hh : (2^b * (1 + rankBudget s d))^(p-1) ≤ 2^H := by
      dsimp only [H]
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left h₂ _
    rw [Nat.pow_succ]
    have := Nat.one_le_pow H 2 (by decide)
    omega
  have h₄ : (H+1)*(k+1) ≤ s ^ (3*(d+1+1)) := by
    have he₁ : b+(E+1) ≤ E*s := by
      have hh := Nat.mul_le_mul hE (show b+1 ≤ s-1 by omega)
      rw [one_mul, Nat.mul_sub, Nat.mul_one] at hh
      omega
    have he₂ : H+1 ≤ E*s*s := by
      have hh := Nat.mul_le_mul he₁ (show p-1 ≤ s-1 by omega)
      rw [Nat.mul_sub (E*s) s 1, Nat.mul_one] at hh
      have hmul : E*s ≤ E*s*s := Nat.le_mul_of_pos_right _ hS
      unfold H
      omega
    rw [show 3*(d+1+1) = 3*(d+1)+3 by omega, Nat.pow_add, pow_succ, pow_two]
    change _ ≤ E * (s*s*s)
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul he₂ (by omega)
  have hfin : (1 + (2^b * (1 + rankBudget s d))^(p-1))^(k+1) ≤ rankBudget s (d+1) := by
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h₄
  have hmid := (Nat.le_self_pow (Nat.succ_ne_zero k) _).trans hfin
  refine ⟨le_trans ?_ hmid,le_trans ?_ hmid,hfin⟩
  · have hle : rankBudget s d ≤ 2^b * (1 + rankBudget s d) := by
      have := Nat.mul_le_mul_right (1 + rankBudget s d) (Nat.one_le_pow b 2 (by decide))
      omega
    exact Nat.add_le_add_left (hle.trans (Nat.le_self_pow (by omega : p-1 ≠ 0) _)) _
  · exact Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _) _

variable {X Y Ω K ι : Type} [Fintype Ω] [Field K] [DecidableEq K] [Fintype ι]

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

private noncomputable def miss (A : Matrix X Y K) (f : X → Y → Bool) (x : X) (y : Y) : ℕ :=
  if A x y = ((f x y).toNat : K) then 0 else 1

private theorem union_errors (k b : ℕ) (r : Ω → X) (c : Ω → Y)
    (hw : Fintype.card ι ≤ 2^b) (A : ι → Matrix X Y K) (f : ι → X → Y → Bool)
    (he : ∀ i, 2^(k+b+1) * (∑ w, miss (A i) (f i) (r w) (c w)) ≤ Fintype.card Ω)
    (bad : Ω → ℕ) (hb : 2^(k+1) * (∑ w, bad w) ≤ Fintype.card Ω)
    (B : Matrix X Y K) (g : X → Y → Bool)
    (hok : ∀ w, (∀ i, A i (r w) (c w) = ((f i (r w) (c w)).toNat : K)) →
      bad w = 0 → B (r w) (c w) = ((g (r w) (c w)).toNat : K)) :
    2^k * (∑ w, miss B g (r w) (c w)) ≤ Fintype.card Ω := by
  let e (i : ι) (w : Ω) := miss (A i) (f i) (r w) (c w)
  have point (w : Ω) : miss B g (r w) (c w) ≤ bad w + ∑ i, e i w := by
    by_cases hs : (∀ i, A i (r w) (c w) = ((f i (r w) (c w)).toNat : K))
    · by_cases hz : bad w = 0
      · simp [miss,hok w hs hz]
      · unfold miss; split <;> omega
    · obtain ⟨i,hi⟩ := not_forall.mp hs
      have h₀ : e i w = 1 := by simp [e,miss,hi]
      have h₁ : e i w ≤ ∑ j, e j w :=
        Finset.single_le_sum (f := fun j => e j w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      unfold miss; split <;> omega
  have hu : 2^(k+1) * (∑ i, ∑ w, e i w) ≤ Fintype.card Ω := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^b)
    rw [← mul_assoc,← Nat.pow_add,show b+(k+1)=k+b+1 by omega,Finset.mul_sum]
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at ht
    exact ht.trans (Nat.mul_le_mul_right _ hw)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun w _ => point w)
  rw [Finset.sum_add_distrib,Finset.sum_comm] at hh
  have hmm := Nat.mul_le_mul_left (2^k) hh
  rw [Nat.pow_succ, mul_comm _ 2, mul_assoc] at hb hu
  rw [mul_add] at hmm
  omega

variable [Fintype X] [Fintype Y]

private noncomputable def zeroTest (p : ℕ) (A : Matrix X Y K) : Matrix X Y K :=
  Matrix.of fun x y => 1 - (A x y)^(p-1)

omit [DecidableEq K] in
private theorem rank_zeroTest (p : ℕ) (A : Matrix X Y K) :
    (zeroTest p A).rank ≤ 1 + A.rank^(p-1) :=
  (rk_not (Matrix.of fun x y => (A x y)^(p-1))).trans
    (Nat.add_le_add_left (rk_pow A _) 1)

private theorem mod_gate (p : ℕ) [Fact p.Prime] [CharP K p]
    (k b R : ℕ) (r : Ω → X) (c : Ω → Y)
    (hw : Fintype.card ι ≤ 2^b) (A : ι → Matrix X Y K) (f : ι → X → Y → Bool)
    (hr : ∀ i, (A i).rank ≤ R)
    (he : ∀ i, 2^(k+b+1) * (∑ w, miss (A i) (f i) (r w) (c w)) ≤ Fintype.card Ω) :
    ∃ B : Matrix X Y K, B.rank ≤ 1 + (2^b * R)^(p-1) ∧
      2^k * (∑ w, miss B (fun x y => decide ((∑ i, (f i x y).toNat) % p = 0))
        (r w) (c w)) ≤ Fintype.card Ω := by
  let S : Matrix X Y K := Matrix.of fun x y => ∑ i, (1:K) * A i x y
  refine ⟨zeroTest p S, (rank_zeroTest p S).trans ?_, ?_⟩
  · apply Nat.add_le_add_left
    exact Nat.pow_le_pow_left ((rk_sum A (fun _ => 1) R hr).trans (Nat.mul_le_mul_right _ hw)) _
  · apply union_errors k b r c hw A f he (fun _ => 0) (by simp)
    intro w good _
    have hh := mod_test (K := K) p (∑ i, (f i (r w) (c w)).toNat)
    simpa only [zeroTest, S, Matrix.of_apply, one_mul, good, Nat.cast_sum] using hh

private theorem and_gate (p : ℕ) [Fact p.Prime] [CharP K p]
    (k b R : ℕ) (r : Ω → X) (c : Ω → Y)
    (hw : Fintype.card ι ≤ 2^b) (A : ι → Matrix X Y K) (f : ι → X → Y → Bool)
    (hr : ∀ i, (A i).rank ≤ R)
    (he : ∀ i, 2^(k+b+1) * (∑ w, miss (A i) (f i) (r w) (c w)) ≤ Fintype.card Ω) :
    ∃ B : Matrix X Y K, B.rank ≤ (1 + (2^b * (1+R))^(p-1))^(k+1) ∧
      2^k * (∑ w, miss B (fun x y => decide (∀ i, f i x y = true))
        (r w) (c w)) ≤ Fintype.card Ω := by
  let V (i : ι) (w : Ω) := 1 - ((f i (r w) (c w)).toNat : K)
  obtain ⟨t,ht,hbad⟩ := exists_hash (k+1) V
  let D (i : ι) : Matrix X Y K := Matrix.of fun x y => 1 - A i x y
  let S (j : Fin (k+1)) : Matrix X Y K := Matrix.of fun x y => ∑ i, t j i * D i x y
  let B : Matrix X Y K := Matrix.of fun x y => ∏ j, zeroTest p (S j) x y
  refine ⟨B, ?_, ?_⟩
  · have hd (i : ι) : (D i).rank ≤ 1+R := (rk_not (A i)).trans (Nat.add_le_add_left (hr i) 1)
    have htest (j : Fin (k+1)) : (zeroTest p (S j)).rank ≤ 1 + (2^b * (1+R))^(p-1) :=
      (rank_zeroTest p (S j)).trans (Nat.add_le_add_left
        (Nat.pow_le_pow_left ((rk_sum D (t j) _ hd).trans (Nat.mul_le_mul_right _ hw)) _) 1)
    simpa only [Fintype.card_fin] using rk_prod (fun j => zeroTest p (S j)) _ htest
  · apply union_errors k b r c hw A f he _ hbad
    intro w good hcost
    have htst (j : Fin (k+1)) : zeroTest p (S j) (r w) (c w) =
        if (∑ i, t j i * V i w) = 0 then 1 else 0 := by
      have hfr : frobenius K p (∑ i, t j i * V i w) = (∑ i, t j i * V i w) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rcases ht j i with h|h <;> simp [h,V]
      simpa only [zeroTest, S, D, Matrix.of_apply, good, V] using one_test p _ hfr
    by_cases h : ∀ i, f i (r w) (c w) = true
    · have hv (i : ι) : V i w = 0 := by simp [V,h]
      simp [B,htst,hv,h]
    · have hv : ¬ ∀ i, V i w = 0 := by
        intro hz
        apply h
        intro i
        have hh := hz i
        cases hh' : f i (r w) (c w) <;> simp [V,hh'] at hh ⊢
      have hfail : ¬ ∀ j, (∑ i, t j i * V i w) = 0 := by
        intro hh
        simp [hv,hh] at hcost
      obtain ⟨j,hj⟩ := not_forall.mp hfail
      have hz : zeroTest p (S j) (r w) (c w) = 0 := by simp [htst,hj]
      simp only [B,Matrix.of_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz]
      simp [h]

private theorem sim_aux (p : ℕ) [Fact p.Prime] [CharP K p] (b d k s : ℕ)
    (r : Ω → X) (c : Ω → Y) {f : X → Y → Bool} (hf : RC p (2^b) d f)
    (hs : k+d*(b+1)+b+p+2 ≤ s) :
    ∃ A : Matrix X Y K, A.rank ≤ rankBudget s d ∧
      2^k * (∑ w, miss A f (r w) (c w)) ≤ Fintype.card Ω := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  induction hf generalizing k with
  | rect d u v =>
    let U (x : X) := ((u x).toNat : K)
    let V (y : Y) := ((v y).toNat : K)
    let B : Matrix X Y K := Matrix.of (fun x y => U x * V y)
    refine ⟨B, (rk_rect U V).trans (Nat.one_le_pow _ _ (by decide)), ?_⟩
    have h0 (x : X) (y : Y) : B x y = ((u x && v y).toNat : K) := by
      cases hx : u x <;> cases hy : v y <;> simp [B,U,V,hx,hy]
    simp [miss,h0]
  | @neg d f _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A,hr,he⟩ := ih k (by omega)
    let B : Matrix X Y K := Matrix.of (fun x y => 1 - A x y)
    have hn := nextBudget (s:=s) (b:=b) (d:=d) (k:=k) (by omega) hp
    refine ⟨B, (rk_not A).trans ((Nat.add_le_add_left hr 1).trans hn.1), ?_⟩
    refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)).trans he
    intro w _
    unfold miss
    by_cases hh : A (r w) (c w) = ((f (r w) (c w)).toNat : K)
    · cases h' : f (r w) (c w) <;> simp [B,hh,h']
    · rw [ite_eq_right hh]; split <;> omega
  | @pad d f _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A,hr,he⟩ := ih k (by omega)
    have hn := nextBudget (s:=s) (b:=b) (d:=d) (k:=k) (by omega) hp
    exact ⟨A,(le_trans hr (by omega : rankBudget s d ≤ 1 + rankBudget s d)).trans hn.1,he⟩
  | @modp d ι _ hw _ f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using (fun i => ih i (k+b+1) (by omega))
    obtain ⟨B,hB,eB⟩ := mod_gate p k b _ r c hw A f hr he
    have hn := nextBudget (s:=s) (b:=b) (d:=d) (k:=k) (by omega) hp
    exact ⟨B,hB.trans hn.2.1,eB⟩
  | @conj d ι _ hw f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using (fun i => ih i (k+b+1) (by omega))
    obtain ⟨B,hB,eB⟩ := and_gate p k b _ r c hw A f hr he
    have hn := nextBudget (s:=s) (b:=b) (d:=d) (k:=k) (by omega) hp
    exact ⟨B,hB.trans hn.2.2,eB⟩

/-- On any finite sample of input pairs, allowing repetitions, there is a
matrix over K that agrees with the circuit on all but a 2^(-k) fraction. -/
theorem sim (p : ℕ) [Fact p.Prime] [CharP K p] (b d k : ℕ)
    (r : Ω → X) (c : Ω → Y) {f : X → Y → Bool} (hf : RC p (2^b) d f) :
    ∃ A : Matrix X Y K, A.rank ≤ 2 ^ ((b+k+d+p+2)^(10*(d+1))) ∧
      2^k * (∑ w, if A (r w) (c w) = ((f (r w) (c w)).toNat : K) then 0 else 1)
        ≤ Fintype.card Ω := by
  let z := b+k+d+p+2
  have h : k+d*(b+1)+b+p+2 ≤ z^2 := by unfold z; nlinarith
  obtain ⟨A,hr,he⟩ := sim_aux (K:=K) p b d k _ r c hf h
  refine ⟨A,hr.trans ?_,he⟩
  unfold rankBudget
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by unfold z; omega : 0 < z) (by omega)

end PHCC
