import Lifting.Sparse.TwoSided
import Lifting.Sparse.Average
import Lifting.Sparse.Transfer
import Lifting.Sparse.Conclusion
import Lifting.Arbitrary.Characterization

/-!
# Sparse analytic recovery for arbitrary Boolean gadgets

We use inclusive degree bounds here. The old `DegreeLT` and `SOS` predicates
use strict cutoffs, so they are applied at `d+1`. First prove a root budget
under the product of trace bounds. The matrix normalization already
verified for the arbitrary-gadget theorem then gives the PSD-rank bound.
-/
noncomputable section
namespace Arbitrary.Sparse
open Finset Matrix
open scoped MatrixOrder
open Balanced (Word fourier)
open Balanced.Swap (DegreeLT Mat normalize_PSD)
variable {n d r : ℕ} {q f : Word n → ℝ} {B B' C c L : ℝ}

lemma Budget.mono (h : Budget d q B) (hb : B ≤ B') : Budget d q B' := by
  obtain ⟨J,t,a,p,ha,hp,hq,hb'⟩ := h
  exact ⟨J,t,a,p,ha,hp,hq,hb'.trans hb⟩

lemma Budget.scale (h : Budget d q B) (hL : 0 ≤ L) :
    Budget d (fun z => L * q z) (L * B) := by
  obtain ⟨J,t,a,p,ha,hp,hq,hb⟩ := h
  refine ⟨J,t,fun i => L * a i,p,fun i => mul_nonneg hL (ha i),hp,?_,?_⟩
  · intro z
    simp only [hq, Finset.mul_sum, mul_assoc]
  · simpa only [Finset.mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left hb hL

lemma fourier_scalar (a : ℝ) (p : Word n → ℝ) (s : Finset (Fin n)) :
    fourier (fun z => a * p z) s = a * fourier p s := by
  simp only [fourier, mul_assoc, ← mul_expect]

/-- Absorbing the weights gives literal squares and exactly the same budget. -/
theorem Budget.roots (h : Budget d q B) :
    ∃ (J : Type) (_ : Fintype J) (p : J → Word n → ℝ),
      (∀ i, DegreeLT d (p i)) ∧ (∀ z, q z = ∑ i, (p i z)^2) ∧
      (∑ i, (∑ s, |fourier (p i) s|)^2) ≤ B := by
  obtain ⟨J,t,a,p,ha,hp,hq,hb⟩ := h
  refine ⟨J,t,fun i z => Real.sqrt (a i) * p i z,fun i => .smul _ (hp i),?_,?_⟩
  · intro z
    simp only [mul_pow, Real.sq_sqrt (ha _), hq]
  · simpa only [fourier_scalar, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      ← Finset.mul_sum, mul_pow, Real.sq_sqrt (ha _)] using hb

/-- The approximating function and its root budget are witnessed together. -/
def RootRecovery (d : ℕ) (f : Word n → ℝ) (C c L : ℝ) : Prop :=
  ∃ q, Budget (d+1) q (C * 9^d * L) ∧
    (∑ s, |fourier (fun z => f z - q z) s|) ≤ C * Real.exp (-c*d) * L

lemma RootRecovery.scale (h : RootRecovery d f C c 1) (hL : 0 ≤ L) :
    RootRecovery d (fun z => L * f z) C c L := by
  obtain ⟨q,hq,he⟩ := h
  refine ⟨_,(hq.scale hL).mono (by rw [mul_one, mul_comm]),?_⟩
  rw [mul_one] at he
  simp only [← mul_sub, fourier_scalar, abs_mul, abs_of_nonneg hL, ← Finset.mul_sum]
  rw [mul_comm _ L]
  exact mul_le_mul_of_nonneg_left he hL

lemma RootRecovery.sparse (h : RootRecovery d f C c L)
    (hC : 0 < C) (hc : 0 < c) (hL : 0 ≤ L) : SparseConclusion d f C c L := by
  obtain ⟨q,hq,he⟩ := h
  exact sparse_of_budget hC hc hL hq he

variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y)

/-- Root recovery with bounds on the individual traces. -/
def TraceRecovery (C c : ℝ) : Prop :=
  ∀ {n r : ℕ} (d : ℕ) (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    {u v : ℝ}, (∀ x, (A x).PosSemidef) → (∀ y, (B y).PosSemidef) →
    (∀ x, (A x).trace ≤ u) → (∀ y, (B y).trace ≤ v) →
    RootRecovery d (profile G (fun x y => (A x * B y).trace)) C c (u*v)

section
variable [Regular G] [Nonempty X] [Nonempty Y]

private theorem unit_recovery (hc : ∀ b, Connected G b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {n r : ℕ} (d : ℕ) (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r)),
      (∀ x, (A x).PosSemidef) → (∀ y, (B y).PosSemidef) →
      (∀ x, (A x).trace ≤ 1) → (∀ y, (B y).trace ≤ 1) →
      RootRecovery d (profile G (fun x y => (A x * B y).trace)) C c 1 := by
  obtain ⟨K,k,hK,hk,hs⟩ := two_sided_smoothing G hc
  let D := 8 + K^2
  have hD : 0 < D := by unfold D; positivity
  let C := max (9 * (D+D)) (K + K * Real.sqrt D)
  have hb : 9 * (D+D) ≤ C := le_max_left _ _
  have he : K + K * Real.sqrt D ≤ C := le_max_right _ _
  refine ⟨C,k,lt_of_lt_of_le (by positivity) hb,hk,?_⟩
  intro n r d A B hA hB htA htB
  obtain ⟨⟨J,_,F,hF,h₂,h₄⟩,⟨I,_,H,hH,h₂',h₄'⟩⟩ := hs d A B hA hB htA htB
  let U := smooth (postX G) A
  let V := smooth (postY G) B
  let S := fun w => (F w)ᴴ * F w
  let T := fun w => (H w)ᴴ * H w
  refine ⟨pair G S T, (budget_pair G F H hF hH h₄ h₄').mono ?_, ?_⟩
  · rw [mul_one, pow_succ, mul_assoc, mul_comm C]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · have eq : profile G (fun x y => (A x * B y).trace) = pair G U V :=
      funext (profile_smooth G A B)
    rw [eq, mul_one]
    refine (pair_error G U V S T (a := K * Real.exp (-k * d)) (b := K * Real.exp (-k * d))
      (by positivity) (by positivity) zero_le_one (Real.sqrt_nonneg D)
      h₂ h₂' (second_energy G B hB htB) (frame_energy G F h₄ hD.le)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)

end

private lemma unit_factor {Ω : Type} [Nonempty Ω] (A : Ω → Mat (Fin r))
    {u : ℝ} (hp : ∀ x, (A x).PosSemidef) (ht : ∀ x, (A x).trace ≤ u) :
    0 ≤ u ∧ ∃ A' : Ω → Mat (Fin r), (∀ x, (A' x).PosSemidef) ∧
      (∀ x, (A' x).trace ≤ 1) ∧ (∀ x, A x = u • A' x) := by
  obtain ⟨x⟩ := ‹Nonempty Ω›
  have hu := (hp x).trace_nonneg.trans (ht x)
  refine ⟨hu,?_⟩
  rcases hu.eq_or_lt with h|h
  · subst u
    refine ⟨fun _ => 0, fun _ => PosSemidef.zero, by simp, fun y => ?_⟩
    rw [zero_smul]
    exact (hp y).trace_eq_zero_iff.mp (le_antisymm (ht y) (hp y).trace_nonneg)
  · refine ⟨fun y => u⁻¹ • A y,fun y => (hp y).smul (by positivity),?_,?_⟩
    · intro y
      rw [Matrix.trace_smul, smul_eq_mul, inv_mul_le_iff₀ h, mul_one]
      exact ht y
    · intro y
      rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]

private lemma profile_scale (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    (u v : ℝ) :
    profile G (fun x y => ((u • A x) * (v • B y)).trace) =
      fun z => (u*v) * profile G (fun x y => (A x * B y).trace) z := by
  funext z
  simp only [profile, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, mul_assoc, ← mul_expect]
  exact mul_left_comm _ _ _

/-- Theorem 2. The witnesses work for all trace bounds, including zero. -/
theorem root_recovery (hg : Combinatorial G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ TraceRecovery G C c := by
  obtain ⟨x,y,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  obtain ⟨hr,hc⟩ := (good_iff_combinatorial G).mpr hg
  let : Regular G := hr
  obtain ⟨C,k,hC,hk,h⟩ := unit_recovery G hc
  refine ⟨C,k,hC,hk,?_⟩
  intro n r d A B u v hA hB htA htB
  obtain ⟨hu,A',hp,hp',ha⟩ := unit_factor A hA htA
  obtain ⟨hv,B',hq,hq',hb⟩ := unit_factor B hB htB
  simp_rw [ha,hb]
  rw [profile_scale]
  exact (h d A' B' hp hq hp' hq').scale (mul_nonneg hu hv)

/-- The same constants give the linear dependence on the PSD rank. -/
theorem TraceRecovery.rank [Nonempty X] (h : TraceRecovery G C c)
    (d : ℕ) (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    (hA : ∀ x, (A x).PosSemidef) (hB : ∀ y, (B y).PosSemidef)
    (hM : ∀ x y, (A x * B y).trace ≤ L) :
    RootRecovery d (profile G (fun x y => (A x * B y).trace)) C c (r*L) := by
  obtain ⟨A',B',hA',hB',ha,hb,he⟩ := normalize_PSD A B hA hB hM
  have hr := h d A' B' hA' hB' ha hb
  simpa only [he, one_mul, Fintype.card_fin] using hr

/-- With trace bounds one gets both sparse approximation and exact
representation of the Fourier cutoff after a constant shift. -/
theorem sparse_trace_recovery (hg : Combinatorial G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {n r : ℕ} (d : ℕ) (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
      {u v : ℝ}, (∀ x, (A x).PosSemidef) → (∀ y, (B y).PosSemidef) →
      (∀ x, (A x).trace ≤ u) → (∀ y, (B y).trace ≤ v) →
      SparseConclusion d (profile G (fun x y => (A x * B y).trace)) C c (u*v) := by
  obtain ⟨C,c,hC,hc,h⟩ := root_recovery G hg
  refine ⟨C,c,hC,hc,?_⟩
  intro n r d A B u v hA hB ha hb
  obtain ⟨x,y,_⟩ := G.onto false
  have hu := (hA (fun _ => x)).trace_nonneg.trans (ha _)
  have hv := (hB (fun _ => y)).trace_nonneg.trans (hb _)
  exact (h d A B hA hB ha hb).sparse hC hc (mul_nonneg hu hv)

/-- The per-root support bound is independent of the word length,
matrix dimension, number of roots, and matrix entry bound. -/
def SparseTable (C c : ℝ) : Prop :=
  ∀ {n r : ℕ} (d : ℕ) (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    {L : ℝ}, (∀ x, (A x).PosSemidef) → (∀ y, (B y).PosSemidef) →
    (∀ x y, (A x * B y).trace ≤ L) → 0 ≤ L →
    SparseConclusion d (profile G (fun x y => (A x * B y).trace)) C c (r*L)

/-- Sparse SOS recovery with the rank bound. -/
theorem sparse_sos_recovery (hg : Combinatorial G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SparseTable G C c := by
  obtain ⟨x,_,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  obtain ⟨C,c,hC,hc,h⟩ := root_recovery G hg
  refine ⟨C,c,hC,hc,?_⟩
  intro n r d A B L hA hB hM hL
  exact (TraceRecovery.rank G h d A B hA hB hM).sparse hC hc (by positivity)

/-- The graph criterion is also necessary. Forget sparsity and adjust
the old strict degree cutoff by one. -/
theorem sparse_table_iff :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SparseTable G C c) ↔ Combinatorial G := by
  refine ⟨?_,sparse_sos_recovery G⟩
  rintro ⟨C,c,hC,hc,h⟩
  obtain ⟨x,y,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  apply (sos_table_iff G).mp
  refine ⟨2*C*Real.exp c,c,by positivity,hc,?_⟩
  intro n r d hd A B L hA hB hM hL
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨q,hq,he⟩ := (h d A B hA hB hM hL).1
    refine ⟨q,hq.forget,?_⟩
    rw [mul_assoc (2*C), ← Real.exp_add, Nat.cast_succ,
      show c + -c * ((d:ℝ) + 1) = -c * d by ring]
    exact he

end Arbitrary.Sparse
