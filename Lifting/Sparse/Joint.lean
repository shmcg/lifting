import Lifting.Sparse.Recovery
import Lifting.Sparse.Empirical
import Lifting.Sparse.Mixture

/-!
# Compressing the union of Fourier supports

The individual-support conclusion controls the Fourier norm of the error.
Here one common set of characters suffices for all roots, and the error
is in L¹ of any specified probability law on the output cube.
-/
noncomputable section
namespace Arbitrary.Sparse
open Finset
open Balanced (Word fourier)
open Balanced.Swap (DegreeLT Masks Mat)
variable {n d m k : ℕ} {B C c L δ : ℝ} {q f : Word n → ℝ}

/-- The inductive sparse cone gives a literal finite sum of squares. -/
theorem SparseSOS.roots (h : SparseSOS d m q) :
    ∃ (J : Type) (_ : Fintype J) (p : J → Word n → ℝ),
      (∀ i, DegreeLT d (p i)) ∧ (∀ i, RootSupport m (p i)) ∧
      ∀ z, q z = ∑ i, (p i z)^2 := by
  induction h with
  | zero =>
    exact ⟨Empty,inferInstance,fun i => i.elim,fun i => i.elim,fun i => i.elim,by simp⟩
  | @square p hd hs =>
    exact ⟨Unit,inferInstance,fun _ => p,fun _ => hd,fun _ => hs,by simp⟩
  | add _ _ ha hb =>
    obtain ⟨I,_,p,hp,hs,he⟩ := ha
    obtain ⟨J,_,r,hr,ht,hf⟩ := hb
    refine ⟨I ⊕ J,inferInstance,Sum.elim p r,?_,?_,?_⟩
    · rintro (i|j)
      · exact hp i
      · exact hr j
    · rintro (i|j)
      · exact hs i
      · exact ht j
    · simp only [he, hf, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, implies_true]
  | @scale q a ha _ ih =>
    obtain ⟨I,_,p,hp,hs,he⟩ := ih
    refine ⟨I,inferInstance,fun i z => Real.sqrt a * p i z,
      fun i => .smul _ (hp i),fun i => (hs i).smul _,?_⟩
    intro z
    simp only [he, Finset.mul_sum, mul_pow, Real.sq_sqrt ha]

/-- One support set covers every root in the representation. -/
def JointSOS (d m : ℕ) (q : Word n → ℝ) : Prop :=
  ∃ (U : Finset (Masks n)) (J : Type) (_ : Fintype J) (p : J → Word n → ℝ),
    U.card ≤ m ∧ (∀ i, DegreeLT d (p i)) ∧
    (∀ i s, s ∉ U → fourier (p i) s = 0) ∧ (∀ z, q z = ∑ i, (p i z)^2)

lemma joint_average (p : Fin k → Word n → ℝ)
    (hp : ∀ i, DegreeLT d (p i)) (hs : ∀ i, RootSupport m (p i)) :
    JointSOS d (k*m) (fun z => (∑ i, (p i z)^2) / (k:ℝ)) := by
  unfold RootSupport at hs
  choose U hu hf using hs
  refine ⟨univ.biUnion U,Fin k,inferInstance,fun i z => Real.sqrt (k:ℝ)⁻¹ * p i z,
    ?_,fun i => .smul _ (hp i),?_,?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum fun i _ => hu i).trans ?_)
    simp
  · intro i s hs
    have h : s ∉ U i := fun h => hs (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
    rw [fourier_scalar, hf i s h, mul_zero]
  · intro z
    simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)⁻¹),
      ← Finset.mul_sum, div_eq_inv_mul]

/-- L¹ transfer of a pointwise error followed by an integrated error. -/
private lemma add_error (ν : Word n → ℝ) (hν : ∀ z, 0 ≤ ν z) (hν1 : ∑ z, ν z = 1)
    (f g h : Word n → ℝ) {a b : ℝ}
    (h1 : ∀ z, |f z - g z| ≤ a) (h2 : (∑ z, ν z * |g z - h z|) ≤ b) :
    (∑ z, ν z * |f z - h z|) ≤ a+b := by
  have hp (z) := mul_le_mul_of_nonneg_left
    ((abs_sub_le (f z) (g z) (h z)).trans (add_le_add (h1 z) le_rfl)) (hν z)
  refine (sum_le_sum fun z _ => hp z).trans ?_
  rw [show (∑ z, ν z * (a + |g z - h z|)) =
      a + ∑ z, ν z * |g z - h z| by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hν1, one_mul]]
  exact add_le_add le_rfl h2

/-- Explicit bias and finite-sampling errors for any two sample counts. -/
theorem joint_counts (ν : Word n → ℝ) (hν : ∀ z, 0 ≤ ν z) (hν1 : ∑ z, ν z = 1)
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hk : 1 ≤ k) (hB : 0 < B) (hq : Budget d q B) :
    ∃ g, JointSOS d (k*m) g ∧
      (∑ z, ν z * |q z - g z|) ≤ B / (m:ℝ) + B / Real.sqrt k := by
  obtain ⟨J,_,a,p,ha,ha1,hp,hs,hb,he⟩ := bounded_mixture hd hm hB hq
  obtain ⟨u,hu⟩ := empirical ν hν hν1 a ha ha1 (fun i z => (p i z)^2)
    hB.le (fun i z => sq_nonneg _) hb k hk
  refine ⟨_,joint_average (fun i => p (u i)) (fun i => hp _) (fun i => hs _),?_⟩
  refine add_error ν hν hν1 q (fun z => ∑ i, a i * (p i z)^2) _ ?_ hu
  intro z
  rw [abs_sub_comm]
  exact he z

/-- Choosing one sample count and its square gives a cubic bound. -/
def jointSize (B δ : ℝ) : ℕ := (max 1 ⌈2*B/δ⌉₊)^3

theorem joint_compression (ν : Word n → ℝ) (hν : ∀ z, 0 ≤ ν z)
    (hν1 : ∑ z, ν z = 1) (hd : 1 ≤ d) (hδ : 0 < δ) (hq : Budget d q B) :
    ∃ g, JointSOS d (jointSize B δ) g ∧ (∑ z, ν z * |q z - g z|) ≤ δ := by
  by_cases hB : 0 < B
  · let m := max 1 ⌈2*B/δ⌉₊
    have hm : 1 ≤ m := le_max_left _ _
    have hk : 1 ≤ m^2 := one_le_pow₀ hm
    obtain ⟨g,hg,he⟩ := joint_counts ν hν hν1 hd hm hk hB hq
    have heq : jointSize B δ = m^2 * m := pow_succ m 2
    rw [heq]
    refine ⟨g,hg,he.trans ?_⟩
    rw [Nat.cast_pow, Real.sqrt_sq (by positivity : 0 ≤ (m:ℝ)), ← add_div]
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    apply (div_le_iff₀ hm').mpr
    have ht : 2*B/δ ≤ (m:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith only [(div_le_iff₀ hδ).mp ht]
  · have hzero (z) : q z = 0 :=
      le_antisymm ((hq.pointwise z).2.trans (le_of_not_gt hB)) (hq.pointwise z).1
    refine ⟨fun _ => 0,⟨∅,Empty,inferInstance,fun i => i.elim,
      by simp, fun i => i.elim,fun i => i.elim,by simp⟩,?_⟩
    simpa only [hzero, sub_zero, abs_zero, mul_zero, sum_const_zero] using hδ.le

/-- The dimension-free root budget gives a bound for the union of
supports, at an arbitrary additional L¹ cost. -/
theorem RootRecovery.joint (hr : RootRecovery d f C c L)
    (ν : Word n → ℝ) (hν : ∀ z, 0 ≤ ν z) (hν1 : ∑ z, ν z = 1) (hδ : 0 < δ) :
    ∃ g, JointSOS (d+1) (jointSize (C * 9^d * L) δ) g ∧
      (∑ z, ν z * |f z - g z|) ≤ C * Real.exp (-c*d) * L + δ := by
  obtain ⟨q,hq,he⟩ := hr
  obtain ⟨g,hg,herr⟩ := joint_compression ν hν hν1 (Nat.succ_pos _) hδ hq
  exact ⟨g,hg,add_error ν hν hν1 f q g
    (fun z => (abs_le_fourier (fun z => f z - q z) z).trans he) herr⟩

variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y)

/-- Joint support for the profile of a PSD factorization. -/
theorem joint_recovery (hg : Combinatorial G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {n r : ℕ} (d : ℕ) (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
      {L : ℝ}, (∀ x, (A x).PosSemidef) → (∀ y, (B y).PosSemidef) →
      (∀ x y, (A x * B y).trace ≤ L) →
      ∀ (ν : Word n → ℝ), (∀ z, 0 ≤ ν z) → (∑ z, ν z = 1) → ∀ δ : ℝ, 0 < δ →
      ∃ g, JointSOS (d+1) (jointSize (C * 9^d * (r*L)) δ) g ∧
        (∑ z, ν z * |profile G (fun x y => (A x * B y).trace) z - g z|) ≤
          C * Real.exp (-c*d) * (r*L) + δ := by
  obtain ⟨x,_,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  obtain ⟨K,k,hK,hk,h⟩ := root_recovery G hg
  refine ⟨K,k,hK,hk,?_⟩
  intro n r d A B L hA hB hM ν hν hν1 δ hδ
  exact (TraceRecovery.rank G h d A B hA hB hM).joint ν hν hν1 hδ

end Arbitrary.Sparse
