module

public import Lifting.PHCC.Accuracy

@[expose] public section

/-!
# Arbitrary real distributions for probabilistic rank

A majority of three independent samples reduces the error to at most 7ε/9.
Rounding the resulting weights down to integer multiplicities then loses
less mass than this margin allows. The resulting uniform distribution
works at the original error parameter, including equality at ε = 1/3.
-/

namespace PHCC
open Finset

/-- Probabilistic rank with arbitrary real weights. The set of all matrices
of a fixed finite shape over the prime field is finite. -/
def RandomRank {X Y : Type} [Fintype X] [Fintype Y] (p : ℕ) [Fact p.Prime]
    (b : ℕ) (ε : ℝ) (f : X → Y → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Matrix X Y (ZMod p)) (w : Ω → ℝ),
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧ (∀ a, (P a).rank ≤ b) ∧
    ∀ x y, (∑ a, if P a x y = ((f x y).toNat : ZMod p) then 0 else w a) ≤ ε

namespace RandomRank

variable {X Y K Ω : Type} [Fintype X] [Fintype Y] [Fintype Ω]
    [Field K] [DecidableEq K] {p b : ℕ} [Fact p.Prime] {ε : ℝ} {f : X → Y → Bool}

private def bad (c : Bool) (x : K) (w : ℝ) := if x = (c.toNat : K) then 0 else w

/-- Count each triple with two or more errors once, including triples where
all three values are wrong. -/
private theorem pointwise (c : Bool) (x y z : K) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    bad c (maj3 x y z) (a*b*d) ≤
      bad c x a * bad c y b * d + bad c x a * b * bad c z d +
        a * bad c y b * bad c z d - 2 * bad c x a * bad c y b * bad c z d := by
  have hxy (t : K) : maj3 (c.toNat:K) (c.toNat:K) t = c.toNat := by
    cases c <;> simp [maj3]; ring
  have hxz : maj3 (c.toNat:K) y (c.toNat:K) = c.toNat := by
    cases c <;> simp [maj3]; ring
  have hyz : maj3 x (c.toNat:K) (c.toNat:K) = c.toNat := by
    cases c <;> simp [maj3]; ring
  have hw : 0 ≤ a*b*d := mul_nonneg (mul_nonneg ha hb) hd
  unfold bad
  by_cases hx : x = (c.toNat:K) <;> by_cases hy : y = (c.toNat:K) <;>
    by_cases hz : z = (c.toNat:K) <;> simp [hx,hy,hz,hxy,hxz,hyz] <;>
    split <;> linarith only [hw]

private def tripleWeight (w : Ω → ℝ) (a : Ω × Ω × Ω) :=
  w a.1 * w a.2.1 * w a.2.2

private theorem contract (c : Bool) (P : Ω → K) (w : Ω → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : (∑ a, w a) = 1)
    (h : (∑ a, bad c (P a) (w a)) ≤ ε) (he : ε ≤ 1/3) :
    (∑ a : Ω × Ω × Ω, bad c (maj3 (P a.1) (P a.2.1) (P a.2.2))
      (tripleWeight w a)) ≤ 7/9*ε := by
  refine (sum_le_sum (fun a _ => pointwise c (P a.1) (P a.2.1) (P a.2.2)
    (hw a.1) (hw a.2.1) (hw a.2.2))).trans ?_
  simp only [Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← sum_mul, hs, one_mul, mul_one]
  let E := ∑ a, bad c (P a) (w a)
  have h₀ : 0 ≤ E := sum_nonneg fun a _ => by unfold bad; split; exact le_rfl; exact hw _
  have h₁ : 0 ≤ 1 - 3*E := by unfold E; linarith
  have h₂ : 0 ≤ 7 - 6*E := by unfold E; linarith
  have h₃ := mul_nonneg h₀ (mul_nonneg h₁ h₂)
  unfold E at h₃
  nlinarith only [h₃,h]

omit [DecidableEq K] in
private theorem rank_three (A B C : Matrix X Y K) (hA : A.rank ≤ b)
    (hB : B.rank ≤ b) (hC : C.rank ≤ b) :
    Matrix.rank (Matrix.of fun x y => maj3 (A x y) (B x y) (C x y)) ≤ 4*b^3 := by
  by_cases hb : b = 0
  · subst b
    have hz (D : Matrix X Y K) (hd : D.rank ≤ 0) (x : X) (y : Y) : D x y = 0 := by
      obtain ⟨u,v,h⟩ := rk_decompose D
      rw [h]
      exact sum_eq_zero fun i _ => False.elim (Nat.not_lt_zero i.val (i.isLt.trans_le hd))
    have he : (Matrix.of fun x y => maj3 (A x y) (B x y) (C x y)) = 0 := by
      ext x y
      simp [hz A hA, hz B hB, hz C hC, maj3]
    rw [he, Matrix.rank_zero]; exact Nat.zero_le _
  · exact rank_maj3 A B C b (by omega) hA hB hC

private theorem boost (h : RandomRank p b ε f) (he : ε ≤ 1/3) :
    RandomRank p (4*b^3) (7/9*ε) f := by
  obtain ⟨Ω,hΩ,P,w,hw,hs,hr,he'⟩ := h
  let Q := fun a : Ω × Ω × Ω => Matrix.of fun x y =>
    maj3 (P a.1 x y) (P a.2.1 x y) (P a.2.2 x y)
  refine ⟨Ω × Ω × Ω, inferInstance, Q, tripleWeight w, ?_, ?_, ?_, ?_⟩
  · exact fun a => mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)
  · simp only [tripleWeight, Fintype.sum_prod_type, ← mul_sum, hs, mul_one]
  · exact fun a => rank_three _ _ _ (hr a.1) (hr a.2.1) (hr a.2.2)
  · exact fun x y => contract (f x y) (fun a => P a x y) w hw hs (he' x y) he

/-- Replace a sample of weight w by floor(Nw) copies. At most one copy
per original outcome is lost, and no error count is rounded upwards. -/
private theorem round_down (h : RandomRank p b (7/9*ε) f) (he : 0 < ε) :
    PRankEps p b ε f := by
  obtain ⟨Ω,hΩ,P,w,hw,hs,hr,herr⟩ := h
  let N := 9*((Fintype.card Ω:ℝ)+1)
  have hN : 0 < N := by unfold N; positivity
  let copies := fun a => ⌊N*w a⌋₊
  let S := Σ a : Ω, Fin (copies a)
  have hmass : 7/9*N ≤ (Fintype.card S:ℝ) := by
    have hsum := sum_le_sum (s := univ) (fun a _ => (Nat.lt_floor_add_one (N*w a)).le)
    rw [← mul_sum, hs, mul_one, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_one] at hsum
    simp only [S, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum, copies]
    unfold N at *
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)]
  have hpos : 0 < (Fintype.card S:ℝ) := lt_of_lt_of_le (by positivity) hmass
  have hne : Nonempty S := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hpos)
  refine ⟨S, inferInstance, hne, fun s => P s.1, fun s => hr s.1, ?_⟩
  intro x y
  have hb (a : Ω) : ((copies a * (if P a x y = ((f x y).toNat : ZMod p)
      then 0 else 1) : ℕ) : ℝ) ≤
      N * (if P a x y = ((f x y).toNat : ZMod p) then 0 else w a) := by
    by_cases hxy : P a x y = ((f x y).toNat : ZMod p)
    · simp [hxy]
    · simp only [hxy, ite_false, Nat.mul_one]
      exact Nat.floor_le (mul_nonneg hN.le (hw a))
  have hsum := sum_le_sum (s := univ) fun a _ => hb a
  rw [← mul_sum] at hsum
  have hsigma : (∑ s : S, if P s.1 x y = ((f x y).toNat : ZMod p)
      then 0 else 1 : ℕ) = ∑ a, copies a * (if P a x y = ((f x y).toNat : ZMod p)
      then 0 else 1) := by
    unfold S
    rw [Fintype.sum_sigma]
    refine sum_congr rfl ?_
    intro a _
    change (∑ _ : Fin (copies a), if P a x y = ((f x y).toNat : ZMod p)
      then 0 else 1 : ℕ) = _
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsigma, Nat.cast_sum]
  refine hsum.trans ((mul_le_mul_of_nonneg_left (herr x y) hN.le).trans ?_)
  rw [show N * (7/9*ε) = ε * (7/9*N) by ring]
  exact mul_le_mul_of_nonneg_left hmass he.le

/-- Real seed probabilities give uniform finite-seed approximants at the
same accuracy, with a cubic rank overhead. -/
theorem uniform (h : RandomRank p b ε f) (he : 0 < ε) (he' : ε ≤ 1/3) :
    PRankEps p (4*b^3) ε f :=
  (h.boost he').round_down he

end RandomRank

/-- The cubic overhead changes log(1+rank) by at most a factor of five. -/
theorem logb_boost (b : ℕ) :
    Real.logb 2 (1+((4*b^3:ℕ):ℝ)) ≤ 5*Real.logb 2 (1+(b:ℝ)) := by
  have hb : 1 + ((4*b^3:ℕ):ℝ) ≤ (1+(b:ℝ))^5 := by
    push_cast
    linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 2,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 3,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 4,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 5,
      Nat.cast_nonneg (α := ℝ) b]
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hb
  rw [Real.logb_pow] at h
  norm_num at h ⊢
  exact h

end PHCC

/-!
# Squarefree monomials and degree on the Boolean cube

The inductive degree predicate permits arbitrary products. On Boolean
inputs each such expression can be written using only squarefree monomials,
without any increase in degree or any change in its values. This applies
separately to every seed of a probabilistic polynomial.
-/

namespace PHCC
open Finset

/-- A coefficient for each subset of input coordinates, zero above d. -/
def MultilinearAt {n : ℕ} {K : Type} [Field K] (d : ℕ) (P : Bits n → K) : Prop :=
  ∃ a : Finset (Fin n) → K, (∀ S, d < S.card → a S = 0) ∧
    ∀ x, P x = ∑ S : Finset (Fin n), a S * ∏ i ∈ S, ((x i).toNat : K)

variable {n d e : ℕ} {K : Type} [Field K] {P Q : Bits n → K}

namespace MultilinearAt

private def term (K : Type) [Field K] (S : Finset (Fin n)) (x : Bits n) : K :=
  ∏ i ∈ S, ((x i).toNat : K)

/-- Repeated variables can be discarded, since bits are idempotent. -/
private theorem term_mul (S T : Finset (Fin n)) (x : Bits n) :
    term K S x * term K T x = term K (S ∪ T) x := by
  unfold term
  rw [← prod_union_inter]
  by_cases h : ∀ i ∈ S ∩ T, x i = true
  · have hi : (∏ i ∈ S ∩ T, ((x i).toNat : K)) = 1 :=
      prod_eq_one fun i hi => by simp [h i hi]
    rw [hi, mul_one]
  · push Not at h
    obtain ⟨i, hi, hz⟩ := h
    have hu : i ∈ S ∪ T := mem_union_left _ (mem_inter.mp hi).1
    rw [prod_eq_zero hu (by simp [Bool.eq_false_iff.mpr hz]), zero_mul]

private theorem single (a : K) (S : Finset (Fin n)) (hs : S.card ≤ d) :
    MultilinearAt d (fun x => a * term K S x) := by
  refine ⟨fun T => if S = T then a else 0, ?_, ?_⟩
  · intro T ht
    have hne : S ≠ T := by intro he; subst T; omega
    simp [hne]
  · intro x
    simp [ite_mul, term]

private theorem sum {ι : Type} [Fintype ι] (f : ι → Bits n → K)
    (h : ∀ i, MultilinearAt d (f i)) :
    MultilinearAt d (fun x => ∑ i, f i x) := by
  choose a ha he using h
  refine ⟨fun S => ∑ i, a i S, fun S hS => sum_eq_zero (fun i _ => ha i S hS), ?_⟩
  intro x
  simp_rw [he, sum_mul]
  rw [sum_comm]

private theorem mul (hP : MultilinearAt d P) (hQ : MultilinearAt e Q) :
    MultilinearAt (d+e) (fun x => P x * Q x) := by
  obtain ⟨a,ha,hP⟩ := hP
  obtain ⟨b,hb,hQ⟩ := hQ
  let f := fun (S T : Finset (Fin n)) (x : Bits n) =>
    a S * term K S x * (b T * term K T x)
  have hf : ∀ S T, MultilinearAt (d+e) (f S T) := by
    intro S T
    by_cases hu : (S ∪ T).card ≤ d+e
    · convert single (a S * b T) (S ∪ T) hu using 1
      funext x
      unfold f
      rw [← term_mul]
      ring
    · have hz : a S = 0 ∨ b T = 0 := by
        have h := card_union_le S T
        by_cases hd : d < S.card
        · exact .inl (ha S hd)
        · exact .inr (hb T (by omega))
      convert single (0 : K) (∅ : Finset (Fin n)) (by simp : (∅ : Finset (Fin n)).card ≤ d+e)
        using 1
      funext x
      rcases hz with h|h <;> simp [f,h]
  convert sum (fun S x => ∑ T, f S T x) (fun S => sum (f S) (hf S)) using 1
  funext x
  rw [hP, hQ, sum_mul]
  simp_rw [mul_sum]
  rfl

private theorem deg_term (S : Finset (Fin n)) : Deg S.card (term K S) := by
  unfold term
  induction S using Finset.induction_on with
  | empty => simpa using Deg.const (n := n) (1 : K)
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_comm]
    simpa only [prod_insert hi] using Deg.mul (Deg.var i) ih

theorem deg (h : MultilinearAt d P) : Deg d P := by
  obtain ⟨a,ha,he⟩ := h
  rw [funext he]
  refine Deg.sum (fun S x => a S * term K S x) ?_
  intro S
  by_cases hs : S.card ≤ d
  · exact Deg.mono (by omega : 0 + S.card ≤ d) (Deg.mul (Deg.const (a S)) (deg_term S))
  · simpa [ha S (by omega)] using Deg.mono (Nat.zero_le d) (Deg.const (n := n) (0 : K))

end MultilinearAt

/-- Multilinearization preserves every evaluation, including evaluations
on which a probabilistic approximation makes an error. -/
theorem Deg.multilinear (h : Deg d P) : MultilinearAt d P := by
  induction h with
  | const c =>
    simpa [MultilinearAt.term] using
      MultilinearAt.single c (∅ : Finset (Fin n)) (by simp : (∅ : Finset (Fin n)).card ≤ 0)
  | var i =>
    simpa [MultilinearAt.term] using
      MultilinearAt.single (1 : K) {i} (by simp : ({i} : Finset (Fin n)).card ≤ 1)
  | add _ _ hP hQ =>
    obtain ⟨a,ha,hP⟩ := hP
    obtain ⟨b,hb,hQ⟩ := hQ
    refine ⟨fun S => a S + b S, fun S hs => by simp [ha S hs, hb S hs], ?_⟩
    intro x
    simp only [hP, hQ, add_mul, sum_add_distrib]
  | mul _ _ hP hQ => exact MultilinearAt.mul hP hQ
  | mono hde _ hP =>
    obtain ⟨a,ha,hP⟩ := hP
    exact ⟨a, fun S hs => ha S (hde.trans_lt hs), hP⟩

theorem deg_iff_multilinear : Deg d P ↔ MultilinearAt d P :=
  ⟨Deg.multilinear, MultilinearAt.deg⟩

variable {p : ℕ} [Fact p.Prime] {ε : ℝ} {f : Bits n → Bool}

theorem PDegreeEps.multilinear (h : PDegreeEps p d ε f) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, MultilinearAt d (P w)) ∧ ∀ x,
        ((∑ w, if P w x = ((f x).toNat : ZMod p) then 0 else 1 : ℕ) : ℝ)
          ≤ ε * Fintype.card Ω := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  exact ⟨Ω,hΩ,hne,P, fun w => (hP w).multilinear, he⟩

theorem pdegree_eps_iff_multilinear : PDegreeEps p d ε f ↔
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, MultilinearAt d (P w)) ∧ ∀ x,
        ((∑ w, if P w x = ((f x).toNat : ZMod p) then 0 else 1 : ℕ) : ℝ)
          ≤ ε * Fintype.card Ω := by
  refine ⟨PDegreeEps.multilinear, ?_⟩
  rintro ⟨Ω,hΩ,hne,P,hP,he⟩
  exact ⟨Ω,hΩ,hne,P,fun w => (hP w).deg,he⟩

end PHCC

/-!
# Numerical probabilistic rank and probabilistic degree

For each nonnegative error parameter the sets of achievable budgets are
nonempty. A deterministic exact matrix or an exact truth-table polynomial
supplies a witness, so the natural-number infima are attained.
-/

namespace PHCC

open Finset

/-- Minimum rank among all real-weighted pointwise approximants. -/
noncomputable def probabilisticRank {X Y : Type} [Fintype X] [Fintype Y]
    (p : ℕ) [Fact p.Prime] (ε : ℝ) (f : X → Y → Bool) : ℕ :=
  sInf {b | RandomRank p b ε f}

/-- Real-weighted distribution on multilinear polynomials of degree at most d.
Evaluations are over the prime field and errors are measured pointwise. -/
def RandomDegree (p : ℕ) [Fact p.Prime] {n : ℕ} (d : ℕ) (ε : ℝ) (f : Bits n → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : Ω → Bits n → ZMod p) (w : Ω → ℝ),
    (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1 ∧ (∀ a, MultilinearAt d (P a)) ∧
    ∀ x, (∑ a, if P a x = ((f x).toNat : ZMod p) then 0 else w a) ≤ ε

/-- Minimum multilinear degree among all real-weighted approximants. -/
noncomputable def probabilisticDegree (p : ℕ) [Fact p.Prime] {n : ℕ} (ε : ℝ)
    (f : Bits n → Bool) : ℕ :=
  sInf {d | RandomDegree p d ε f}

variable {X Y : Type} [Fintype X] [Fintype Y] {n b p d : ℕ} [Fact p.Prime] {ε : ℝ}

theorem RandomRank.bound {f : X → Y → Bool} (h : RandomRank p b ε f) :
    probabilisticRank p ε f ≤ b :=
  Nat.sInf_le (s := {r | RandomRank p r ε f}) h

theorem rank_witness (p : ℕ) [Fact p.Prime] {ε : ℝ} (he : 0 ≤ ε) (f : X → Y → Bool) :
    RandomRank p (probabilisticRank p ε f) ε f := by
  apply Nat.sInf_mem (s := {b | RandomRank p b ε f})
  let M := Matrix.of fun x y => ((f x y).toNat : ZMod p)
  refine ⟨M.rank, Unit, inferInstance, fun _ => M, fun _ => 1, fun _ => zero_le_one,
    by simp, fun _ => le_rfl, ?_⟩
  intro x y
  simpa [M] using he

namespace Measures

variable {K : Type} [Field K]

/-- Each literal is a coordinate or its complement. -/
private theorem literal (i : Fin n) (z : Bool) :
    Deg 1 (fun x : Bits n => if x i = z then (1:K) else 0) := by
  cases z
  · convert (Deg.var (K := K) i).complement using 1
    funext x
    cases h : x i <;> simp [h]
  · convert Deg.var (K := K) i using 1
    funext x
    cases x i <;> simp

/-- The product of the n matching literals is the indicator of one point. -/
private theorem point (z : Bits n) :
    Deg n (fun x : Bits n => if x = z then (1:K) else 0) := by
  have product (s : Finset (Fin n)) :
      Deg s.card (fun x : Bits n => ∏ i ∈ s, if x i = z i then (1:K) else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using Deg.const (n := n) (1:K)
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi, Nat.add_comm]
      simpa only [prod_insert hi] using Deg.mul (literal i (z i)) ih
  have hall := product univ
  rw [card_univ, Fintype.card_fin] at hall
  convert hall using 1
  funext x
  by_cases h : x = z
  · simp [h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h, prod_eq_zero (mem_univ i) (ite_eq_right hi)]

/-- Interpolate any function by a sum of weighted point indicators. -/
theorem exact_polynomial (f : Bits n → K) : MultilinearAt n f := by
  let term := fun (z x : Bits n) => f z * (if x = z then 1 else 0)
  have ht (z : Bits n) : Deg n (term z) := by
    simpa only [zero_add, term] using (Deg.const (f z)).mul (point z)
  apply Deg.multilinear
  convert Deg.sum term ht using 1
  funext x
  rw [Fintype.sum_eq_single x]
  · simp [term]
  · intro z hz
    simp [term, Ne.symm hz]

end Measures

theorem RandomDegree.bound {f : Bits n → Bool} (h : RandomDegree p d ε f) :
    probabilisticDegree p ε f ≤ d :=
  Nat.sInf_le (s := {e | RandomDegree p e ε f}) h

theorem RandomDegree.full (p : ℕ) [Fact p.Prime] {ε : ℝ} (he : 0 ≤ ε) (f : Bits n → Bool) :
    RandomDegree p n ε f := by
  refine ⟨Unit, inferInstance, fun _ x => ((f x).toNat : ZMod p), fun _ => 1,
    fun _ => zero_le_one, by simp, fun _ => Measures.exact_polynomial _, ?_⟩
  intro x
  simpa using he

theorem degree_witness (p : ℕ) [Fact p.Prime] {ε : ℝ} (he : 0 ≤ ε) (f : Bits n → Bool) :
    RandomDegree p (probabilisticDegree p ε f) ε f :=
  Nat.sInf_mem (s := {d | RandomDegree p d ε f}) ⟨n, RandomDegree.full p he f⟩

/-- A uniform seed is an instance of a real-weighted distribution. -/
theorem PDegreeEps.weighted {f : Bits n → Bool} (h : PDegreeEps p d ε f) :
    RandomDegree p d ε f := by
  obtain ⟨Ω,hΩ,hne,P,hP,herr⟩ := h.multilinear
  have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine ⟨Ω,hΩ,P,fun _ => 1/(Fintype.card Ω:ℝ),fun _ => by positivity,?_,hP,?_⟩
  · simp [hc.ne']
  intro x
  have he := (div_le_iff₀ hc).mpr (herr x)
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Finset.sum_div,
    ite_div, zero_div] at he
  exact he

theorem PDegreeEps.bound {f : Bits n → Bool} (h : PDegreeEps p d ε f) :
    probabilisticDegree p ε f ≤ d :=
  h.weighted.bound

end PHCC
