module

public import Lifting.PHCC.Geometry
public import Lifting.PHCC.Growth
public import Mathlib.Algebra.Field.ZMod

/-! Probabilistic degree, error reduction, and simulation by low-rank matrices. -/

@[expose] public section

namespace PHCC

open Filter

/-- Functions on the Boolean cube representable by polynomials of degree
at most d. Variables are the usual zero-one embeddings into K. -/
inductive Deg {n : ℕ} {K : Type} [CommRing K] : ℕ → (Bits n → K) → Prop
  | const (c : K) : Deg 0 (fun _ => c)
  | var (i : Fin n) : Deg 1 (fun x => ((x i).toNat : K))
  | add {d : ℕ} {f g : Bits n → K} : Deg d f → Deg d g → Deg d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : Bits n → K} :
      Deg d f → Deg e g → Deg (d+e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : Bits n → K} : d ≤ e → Deg d f → Deg e f

/-- A uniform random seed gives pointwise error at most a third at each
sufficiently large input length. -/
def PLDegree (p : ℕ) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ d : ℕ → ℕ, PL d ∧ ∀ᶠ n in atTop,
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, Deg (d n) (P w)) ∧
      ∀ z, 3 * (∑ w, if P w z = ((F n (∑ i, (z i).toNat)).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω

end PHCC

namespace PHCC

open Finset

variable {Z K Ω : Type} [Field K] [DecidableEq K] [Fintype Ω] [Nonempty Ω]

/-- Multilinear majority agrees with a common Boolean value even if
the third input is an arbitrary field element. -/
def maj3 (x y z : K) : K := x*y + x*z + y*z - 2*x*y*z

def mismatch (b : Bool) (x : K) : ℕ :=
  if x = (b.toNat : K) then 0 else 1

private theorem maj3_bound (b : Bool) (x y z : K) :
    mismatch b (maj3 x y z) + 2 * mismatch b x * mismatch b y * mismatch b z ≤
      mismatch b x * mismatch b y + mismatch b x * mismatch b z + mismatch b y * mismatch b z := by
  have hxy (t : K) : maj3 (b.toNat:K) (b.toNat:K) t = b.toNat := by
    cases b <;> simp [maj3]; ring
  have hxz : maj3 (b.toNat:K) y (b.toNat:K) = b.toNat := by
    cases b <;> simp [maj3]; ring
  have hyz : maj3 x (b.toNat:K) (b.toNat:K) = b.toNat := by
    cases b <;> simp [maj3]; ring
  unfold mismatch
  by_cases hx : x = (b.toNat:K) <;> by_cases hy : y = (b.toNat:K) <;>
    by_cases hz : z = (b.toNat:K) <;> simp [hx,hy,hz,hxy,hxz,hyz] <;>
    split <;> decide

def triple (P : Ω → Z → K) (w : Ω × Ω × Ω) (z : Z) : K :=
  maj3 (P w.1 z) (P w.2.1 z) (P w.2.2 z)

def errors (P : Ω → Z → K) (f : Z → Bool) (z : Z) : ℕ :=
  ∑ w, mismatch (f z) (P w z)

omit [Nonempty Ω] in
private theorem triple_errors (P : Ω → Z → K) (f : Z → Bool) (z : Z) :
    errors (triple P) f z + 2 * (errors P f z)^3 ≤
      3 * (errors P f z)^2 * Fintype.card Ω := by
  have h := sum_le_sum (s := univ) fun w : Ω × Ω × Ω => fun _ =>
    maj3_bound (f z) (P w.1 z) (P w.2.1 z) (P w.2.2 z)
  simp only [Fintype.sum_prod_type, sum_add_distrib, ← mul_sum, ← sum_mul,
    sum_const, card_univ, smul_eq_mul] at h
  unfold errors triple
  simp only [Fintype.sum_prod_type]
  linarith only [h]

private theorem contract {b n c r s : ℕ} (h : c + 2*b^3 ≤ 3*b^2*n)
    (he : r*b ≤ s*n) (hr : 3*s ≤ r) (hp : 0 < r) :
    (9*r)*c ≤ (7*s)*(n*(n*n)) := by
  have hb : 3*b ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      r * (3*b) = 3*(r*b) := by ring
      _ ≤ 3*(s*n) := Nat.mul_le_mul_left _ he
      _ = (3*s)*n := by ring
      _ ≤ r*n := Nat.mul_le_mul_right _ hr
  have h' : 9*c ≤ 7*b*n^2 := by
    zify at h hb ⊢
    have h₁ : 0 ≤ (n:ℤ) - 3*b := by linarith
    have h₂ : 0 ≤ 7*(n:ℤ) - 6*b := by linarith
    nlinarith only [h, mul_nonneg (Int.natCast_nonneg b) (mul_nonneg h₁ h₂)]
  calc
    9*r*c = r*(9*c) := by ring
    _ ≤ r*(7*b*n^2) := Nat.mul_le_mul_left _ h'
    _ = 7*n^2*(r*b) := by ring
    _ ≤ 7*n^2*(s*n) := Nat.mul_le_mul_left _ he
    _ = 7*s*(n*(n*n)) := by ring

omit [Nonempty Ω] in
private theorem warmup (P : Ω → Z → K) (f : Z → Bool) (z : Z)
    (he : 3 * errors P f z ≤ Fintype.card Ω) :
    3 * 2 * errors (triple (triple (triple P))) f z ≤
      Fintype.card ((Ω × Ω × Ω) × (Ω × Ω × Ω) × (Ω × Ω × Ω)) ^ 3 := by
  have h₁ := contract (r := 3) (s := 1) (triple_errors P f z)
    (by simpa using he) (by decide) (by decide)
  have h₂ := contract (r := 27) (s := 7) (triple_errors (triple P) f z)
    (by simpa only [Fintype.card_prod] using h₁) (by decide) (by decide)
  have h₃ := contract (r := 243) (s := 49) (triple_errors (triple (triple P)) f z)
    (by simpa only [Fintype.card_prod] using h₂) (by decide) (by decide)
  rw [pow_succ', sq]
  omega

omit [Nonempty Ω] in
theorem double_accuracy (P : Ω → Z → K) (f : Z → Bool) (z : Z) (k : ℕ)
    (he : 3 * 2^k * errors P f z ≤ Fintype.card Ω) :
    3 * 2^(k+k) * errors (triple P) f z ≤ Fintype.card (Ω × Ω × Ω) := by
  have h := (Nat.le_add_right _ _).trans (triple_errors P f z)
  rw [Fintype.card_prod, Fintype.card_prod]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [pow_add]
  have h' := Nat.mul_le_mul_right (Fintype.card Ω) (Nat.pow_le_pow_left he 2)
  linarith only [h']

private theorem iter_boost
    (Good : ℕ → (Z → K) → Prop)
    (maj : ∀ {d P Q R}, Good d P → Good d Q → Good d R →
      Good (3*d) (fun z => maj3 (P z) (Q z) (R z)))
    (f : Z → Bool) (d t : ℕ) (P : Ω → Z → K) (hG : ∀ w, Good d (P w))
    (he : ∀ z, 3 * errors P f z ≤ Fintype.card Ω) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (Q : Ω' → Z → K),
      (∀ w, Good (3^t*(27*d)) (Q w)) ∧
        ∀ z, 3 * 2^(2^t) * errors Q f z ≤ Fintype.card Ω' := by
  induction t with
  | zero =>
    refine ⟨_,inferInstance,inferInstance,triple (triple (triple P)),?_,?_⟩
    · intro w
      rw [pow_zero,one_mul,show 27*d = 3*(3*(3*d)) by ring]
      have h₁ : ∀ w, Good (3*d) (triple P w) := fun _ => maj (hG _) (hG _) (hG _)
      have h₂ : ∀ w, Good (3*(3*d)) (triple (triple P) w) :=
        fun _ => maj (h₁ _) (h₁ _) (h₁ _)
      exact maj (h₂ _) (h₂ _) (h₂ _)
    · intro z
      rw [pow_zero, pow_one, Fintype.card_prod, Fintype.card_prod _ _]
      simpa only [Fintype.card_prod, pow_succ', pow_zero, one_mul, mul_one] using warmup P f z (he z)
  | succ t ih =>
    obtain ⟨Ω',hF,hN,Q,hQ,hE⟩ := ih
    refine ⟨_,inferInstance,inferInstance,triple Q,?_,?_⟩
    · intro w
      rw [pow_succ',mul_assoc]
      exact maj (hQ _) (hQ _) (hQ _)
    · intro z
      rw [pow_succ, mul_two]
      exact double_accuracy Q f z _ (hE z)

/-- Independent ternary majority amplifies pointwise success for an arbitrary
degree-like property. Three initial rounds bring the error below 1/6. Each
subsequent round doubles the number of bits of accuracy while tripling cost. -/
theorem boost
    (Good : ℕ → (Z → K) → Prop)
    (mono : ∀ {a b P}, a ≤ b → Good a P → Good b P)
    (maj : ∀ {d P Q R}, Good d P → Good d Q → Good d R →
      Good (3*d) (fun z => maj3 (P z) (Q z) (R z)))
    (f : Z → Bool) (d k : ℕ) (P : Ω → Z → K) (hG : ∀ w, Good d (P w))
    (he : ∀ z, 3 * (∑ w, if P w z = ((f z).toNat : K) then 0 else 1) ≤ Fintype.card Ω) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (_ : Nonempty Ω') (Q : Ω' → Z → K),
      (∀ w, Good (108*(k+1)^2*d) (Q w)) ∧
      ∀ z, 2^k * (∑ w, if Q w z = ((f z).toNat : K) then 0 else 1) ≤ Fintype.card Ω' := by
  let t := (Nat.log 2 (k+1)).succ
  obtain ⟨Ω',hF,hN,Q,hQ,hE⟩ := iter_boost Good maj f d t P hG he
  refine ⟨Ω',hF,hN,Q,?_,?_⟩
  · intro w
    refine mono ?_ (hQ w)
    have h : 2^t ≤ 2*(k+1) := by
      rw [show t = (Nat.log 2 (k+1)).succ from rfl, Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero k))
    have h' : 3^t ≤ (2*(k+1))^2 := by
      refine (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) t).trans ?_
      rw [← pow_mul, mul_comm 2 t, pow_mul]
      exact Nat.pow_le_pow_left h 2
    refine (Nat.mul_le_mul_right (27*d) h').trans ?_
    exact le_of_eq (by ring)
  · intro z
    have h : k < 2^t := Nat.lt_trans (Nat.lt_succ_self k)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k+1))
    refine (Nat.mul_le_mul_right _ ?_).trans (hE z)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h.le).trans
      (Nat.le_mul_of_pos_left _ (by decide))

/-- Fix a single amplified sample for any finite list of inputs, allowing
repetitions in the list. -/
theorem boost_fix
    (Good : ℕ → (Z → K) → Prop)
    (mono : ∀ {a b P}, a ≤ b → Good a P → Good b P)
    (maj : ∀ {d P Q R}, Good d P → Good d Q → Good d R →
      Good (3*d) (fun z => maj3 (P z) (Q z) (R z)))
    (f : Z → Bool) (d k : ℕ) (P : Ω → Z → K) (hG : ∀ w, Good d (P w))
    (he : ∀ z, 3 * (∑ w, if P w z = ((f z).toNat : K) then 0 else 1) ≤ Fintype.card Ω)
    {I : Type} [Fintype I] (r : I → Z) :
    ∃ Q, Good (108*(k+1)^2*d) Q ∧
      2^k * (∑ i, if Q (r i) = ((f (r i)).toNat : K) then 0 else 1) ≤ Fintype.card I := by
  obtain ⟨Ω',hF,hN,Q,hQ,hE⟩ := boost Good mono maj f d k P hG he
  have h : (∑ w, 2^k * (∑ i, if Q w (r i) = ((f (r i)).toNat : K) then 0 else 1))
      ≤ ∑ _w : Ω', Fintype.card I := by
    rw [← mul_sum, sum_comm, mul_sum]
    have hh := sum_le_sum (s := univ) (fun i _ => hE (r i))
    simpa only [sum_const,card_univ,smul_eq_mul,mul_comm] using hh
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨Q w,hQ w,hw⟩

end PHCC

/-!
# From probabilistic degree to approximation rank

A word in d variable names, allowing a blank in every slot, encodes a
monomial of degree at most d. This representation is redundant but keeps
the bound on dimension elementary, and multiplication is concatenation.
-/
namespace PHCC
open Submodule

section Columns
variable {n d e : ℕ} {K R : Type} [Field K] [CommRing R]

private def wordEval (K : Type) [Field K] (w : Fin d → Option (Fin n))
    (x : Bits n) : K :=
  ∏ j, (w j).elim 1 (fun i => ((x i).toNat : K))

private noncomputable def wordSpace (K : Type) [Field K] (n d : ℕ) :
    Submodule K (Bits n → K) :=
  span K (Set.range (wordEval (d:=d) (n:=n) K))

private theorem one_in_words : (1 : Bits n → K) ∈ wordSpace K n d := by
  apply subset_span
  refine ⟨fun _ : Fin d => none,?_⟩
  funext x
  simp [wordEval]

private theorem mul_in_words {P Q : Bits n → K} (hP : P ∈ wordSpace K n d)
    (hQ : Q ∈ wordSpace K n e) : P * Q ∈ wordSpace K n (d+e) := by
  unfold wordSpace at hP hQ
  induction hP, hQ using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    apply subset_span
    refine ⟨Fin.append u v,?_⟩
    funext z
    simp [wordEval,Fin.prod_univ_add]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ hu hv =>
    rw [add_mul]
    exact Submodule.add_mem _ hu hv
  | add_right _ _ _ _ _ _ hu hv =>
    rw [mul_add]
    exact Submodule.add_mem _ hu hv
  | smul_left _ _ _ _ _ hu =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hu
  | smul_right _ _ _ _ _ hu =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hu

private theorem and_column (φ : R →+* K) {f : Bits n → R} (hf : Deg d f) (y : Bits n) :
    (fun x : Bits n => φ (f (fun i => x i && y i))) ∈ wordSpace K n d := by
  induction hf with
  | const c =>
    have h := (wordSpace K n 0).smul_mem (φ c) one_in_words
    convert h using 1
    funext x
    simp
  | var i =>
    by_cases hi : y i = true
    · apply subset_span
      refine ⟨fun _ : Fin 1 => some i, ?_⟩
      funext x
      simp [wordEval,hi]
    · have hy : y i = false := Bool.eq_false_iff.mpr hi
      simp [hy]
      exact Submodule.zero_mem _
  | add _ _ ha hb =>
    simp only [map_add]
    exact Submodule.add_mem _ ha hb
  | mul _ _ ha hb =>
    simp only [map_mul]
    exact mul_in_words ha hb
  | mono h _ ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [mul_one] using mul_in_words ih (one_in_words (d:=a))

/-- Arbitrary coefficient embeddings, including from the prime field. -/
theorem degree_and_rank (φ : R →+* K) {f : Bits n → R} (hf : Deg d f) :
    Matrix.rank (Matrix.of fun x y : Bits n => φ (f (fun i => x i && y i))) ≤ (n+1)^d := by
  rw [← Matrix.finrank_span_range_col]
  apply le_trans (b := Module.finrank K (wordSpace K n d))
  · apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact and_column φ hf y
  · have h := finrank_range_le_card (R:=K) (wordEval (n:=n) (d:=d) K)
    simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] at h
    exact h

end Columns

private theorem degree_maj {K : Type} [Field K] {n d : ℕ} {P Q R : Bits n → K}
    (hp : Deg d P) (hq : Deg d Q) (hr : Deg d R) :
    Deg (3*d) (fun z => maj3 (P z) (Q z) (R z)) := by
  have h₁ := Deg.add (Deg.add (hp.mul hq) (hp.mul hr)) (hq.mul hr)
  have h₂ := (Deg.const (-2 : K)).mul hp |>.mul hq |>.mul hr
  have h := Deg.add (Deg.mono (by omega : d+d ≤ 3*d) h₁)
    (Deg.mono (by omega : 0+d+d+d ≤ 3*d) h₂)
  convert h using 1
  funext x
  unfold maj3
  ring

/-- Amplify a pointwise probabilistic polynomial and choose a single
approximation for the given list of AND-lifted inputs. -/
theorem degree_sim (K : Type) [Field K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {n d : ℕ} {f : Bits n → Bool} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Bits n → ZMod p) (hG : ∀ w, Deg d (P w))
    (he : ∀ z, 3 * (∑ w, if P w z = ((f z).toNat : ZMod p) then 0 else 1) ≤ Fintype.card Ω)
    (k : ℕ) {I : Type} [Fintype I] (r c : I → Bits n) :
    ∃ A : Matrix (Bits n) (Bits n) K, A.rank ≤ (n+1)^(108*(k+1)^2*d) ∧
      2^k * (∑ i, if A (r i) (c i) = ((f (fun j => r i j && c i j)).toNat : K)
        then 0 else 1) ≤ Fintype.card I := by
  let z (i : I) : Bits n := fun j => r i j && c i j
  obtain ⟨Q,hQ,hE⟩ := boost_fix Deg Deg.mono degree_maj f d k P hG he z
  let φ := ZMod.castHom (show p ∣ p from dvd_refl _) K
  exact ⟨_,degree_and_rank φ hQ,
    (Nat.mul_le_mul_left (2^k) (Finset.sum_le_sum (fun i _ => by
      by_cases h : Q (z i) = ((f (z i)).toNat : ZMod p)
      · change (if φ (Q (z i)) = ((f (z i)).toNat : K) then (0:ℕ) else 1) ≤ _
        simp [h]
      · rw [ite_eq_right h]; split <;> omega))).trans hE⟩

end PHCC
