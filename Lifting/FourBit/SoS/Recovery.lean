module

public import Lifting.FourBit.SoS.Normalize
public import Lifting.FourBit.SoS.Trace
public import Lifting.FourBit.SoS.Degree
public import Lifting.FourBit.Gadget
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Recovery for the four-bit gadget, conditional on smoothing of matrix squares. -/

@[expose] public section

noncomputable section
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset
namespace SOSLift
open Gadget
variable {ι R J : Type} {d : ℕ}
abbrev Word (ι : Type) := ι → Bool
abbrev Addr (ι : Type) := ι → Fin 4
abbrev Col (ι : Type) := ι → Fin 4
abbrev Mat (R : Type) := Matrix R R ℝ

inductive SOS (d : ℕ) : (Word ι → ℝ) → Prop
  | zero : SOS d (fun _ => 0)
  | square {f : Word ι → ℝ} (h : DegreeLT d f) : SOS d (fun x => f x ^ 2)
  | add {f g : Word ι → ℝ} (hf : SOS d f) (hg : SOS d g) :
      SOS d (fun x => f x + g x)
  | scale {f : Word ι → ℝ} {a : ℝ} (h : 0 ≤ a) (hf : SOS d f) :
      SOS d (fun x => a * f x)

lemma sum_closed {Z : Type} (P : (Z → ℝ) → Prop) (h₀ : P (fun _ => 0))
    (ha : ∀ f g, P f → P g → P (fun x => f x + g x))
    (s : Finset J) (f : J → Z → ℝ) (hf : ∀ j, P (f j)) :
    P (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h₀
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ha _ _ (hf j) ih


lemma SOS.sum {f : J → Word ι → ℝ} (s : Finset J) (h : ∀ j, SOS d (f j)) :
    SOS d (fun z => ∑ j ∈ s, f j z) :=
  sum_closed _ .zero (fun _ _ => SOS.add) s f h

lemma SOS.avg [Fintype J] {f : J → Word ι → ℝ} (h : ∀ j, SOS d (f j)) :
    SOS d (fun z => 𝔼 j, f j z) := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  exact .scale (by positivity) (.sum univ h)

variable [Fintype R] [Fintype J]

theorem gram_sos (H : Word ι → Matrix J R ℝ)
    (hH : ∀ j k, DegreeLT d (fun z => H z j k)) (B : Mat R) (hB : B.PosSemidef) :
    SOS d (fun z => ((H z)ᴴ * H z * B).trace) := by
  classical
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hB)
  simp only [star_eq_conjTranspose]
  let V := fun z => H z * Dᴴ
  have hg (z) : ((H z)ᴴ * H z * (Dᴴ * D)).trace =
      ∑ i, ∑ j, (V z j i)^2 := by
    rw [Matrix.trace_mul_cycle']
    have eq : D * ((H z)ᴴ * H z * Dᴴ) = (V z)ᴴ * V z := by
      simp [V, Matrix.mul_assoc]
    rw [eq]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  simp_rw [hg]
  apply SOS.sum
  intro i
  apply SOS.sum
  intro j
  apply SOS.square
  simp only [V, Matrix.mul_apply]
  exact sum_closed _ .zero (fun _ _ => DegreeLT.add) univ
    (fun k z => H z j k * Dᴴ k i) (fun k => by
      simp_rw [mul_comm _ (Dᴴ k i)]
      exact .smul _ (hH j k))

variable [Fintype ι] [DecidableEq ι] [DecidableEq R]

def profile (A : Addr ι → Mat R) (b : Col ι) (z : Word ι) :=
  𝔼 e, A (sampleWord b z e)

omit [Fintype R] [DecidableEq R] in
theorem profile_twist (A : Addr ι → Mat R) (b : Col ι) (z w : Word ι) :
    profile A (twist w b) (shift w z) = profile A b z := by
  simp only [profile, sampleWord_twist]

omit [DecidableEq R] in
theorem profile_trace (A : Addr ι → Mat R) (B : Mat R) (b : Col ι) (z : Word ι) :
    (profile A b z * B).trace = 𝔼 e, (A (sampleWord b z e) * B).trace := by
  simp only [profile, Finset.expect, Matrix.smul_mul, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum]


/-- Matrix-square smoothing, at fixed dimension, degree and error.
Only degree after fixing the column word is needed. -/
def Smooth (ι R : Type) [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    (d : ℕ) (err : ℝ) : Prop :=
  ∀ A : Addr ι → Mat R, (∀ x, (A x).PosSemidef) → (∀ x, A x ≤ 1) →
    ∃ (k : ℕ) (H : Col ι → Word ι → Matrix (Fin k) R ℝ),
      (∀ b j i, DegreeLT d (fun z => H b z j i)) ∧
      (𝔼 p : Col ι × Word ι, ‖profile A p.1 p.2 - (H p.1 p.2)ᴴ * H p.1 p.2‖) ≤ err


theorem recover (A : Addr ι → Mat R) (B : Col ι → Mat R)
    {err L ξ : ℝ} (hL : 0 ≤ L)
    (hA : ∀ x, (A x).PosSemidef) (ha : ∀ x, A x ≤ 1)
    (hB : ∀ b, (B b).PosSemidef) (hb : ∀ b, (B b).trace ≤ L)
    (f : Word ι → ℝ)
    (approx : ∀ x b, |(A x * B b).trace - f (word x b)| ≤ ξ)
    (smooth : Smooth ι R d err) :
    ∃ h, SOS d h ∧ ∀ z, |h z - f z| ≤ err * L + ξ := by
  obtain ⟨k,H,hH,he⟩ := smooth A hA ha
  let G := fun (p : Col ι × Word ι) z => H (twist p.2 p.1) (shift p.2 z)
  let t := fun (p : Col ι × Word ι) z => ((G p z)ᴴ * G p z * B p.1).trace
  refine ⟨fun z => 𝔼 p, t p z, SOS.avg (f := t) ?_, ?_⟩
  · intro p
    refine gram_sos (G p) (fun j i => ?_) _ (hB p.1)
    exact (hH (twist p.2 p.1) j i).comp (fun a v => (p.2 a ^^ v))

  intro z
  let E := fun p : Col ι × Word ι => ‖profile A p.1 p.2 - (H p.1 p.2)ᴴ * H p.1 p.2‖
  have hprof (b) : |(profile A b z * B b).trace - f z| ≤ ξ := by
    rw [profile_trace, ← Fintype.expect_const (ι := Word ι) (f z),
      ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le univ_nonempty ?_)
    intro e _
    simpa only [word_sampleWord] using approx (sampleWord b z e) b
  have hp (p : Col ι × Word ι) :
      |t p z - f z| ≤ E (randomize z p) * L + ξ := by
    apply (abs_sub_le _ (profile A p.1 z * B p.1).trace _).trans
    refine add_le_add ?_ (hprof _)
    rw [abs_sub_comm]
    change |(profile A p.1 z * B p.1).trace - ((G p z)ᴴ * G p z * B p.1).trace| ≤
      ‖profile A (twist p.2 p.1) (shift p.2 z) - (G p z)ᴴ * G p z‖ * L
    rw [profile_twist, ← Matrix.trace_sub, ← Matrix.sub_mul]
    exact (trace_bound _ _ (hB _)).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  rw [← Fintype.expect_const (ι := Col ι × Word ι) (f z),
      ← Finset.expect_sub_distrib]
  apply (Finset.abs_expect_le _ _).trans
  apply (Finset.expect_le_expect (fun p _ => hp p)).trans
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.expect_mul,
      Fintype.expect_equiv (randomize z) _ E (fun _ => rfl)]
  exact add_le_add (mul_le_mul_of_nonneg_right he hL) le_rfl


def Separated (d : ℕ) (f : Word ι → ℝ) (δ : ℝ) : Prop :=
  ∀ g, SOS d g → ∀ ε, (∀ z, |g z - f z| ≤ ε) → δ ≤ ε

def ApproxPSD (r : ℕ) (f : Word ι → ℝ) (ξ : ℝ) : Prop :=
  ∃ (A : Addr ι → Mat (Fin r)) (B : Col ι → Mat (Fin r)),
    (∀ x, (A x).PosSemidef) ∧ (∀ b, (B b).PosSemidef) ∧
    ∀ x b, |(A x * B b).trace - f (word x b)| ≤ ξ

theorem rank_from_smoothing {r : ℕ} {ξ c C δ M : ℝ} {f : Word ι → ℝ}
    (hξ : 0 ≤ ξ) (hM : 0 ≤ M) (hf : ∀ z, f z ≤ M)
    (hs : Separated d f δ) (hfac : ApproxPSD r f ξ)
    (smooth : Smooth ι (Fin r) d (C * r * Real.exp (-c * d))) :
    (δ - ξ) * Real.exp (c * d) ≤ C * (r : ℝ)^2 * (M + ξ) := by
  obtain ⟨A,B,hA,hB,hfct⟩ := hfac
  have hb (x b) : (A x * B b).trace ≤ M + ξ := by
    linarith [(abs_le.mp (hfct x b)).2, hf (word x b)]
  obtain ⟨A',B',ha,hb',ha',htr,he⟩ := normalize_PSD A B hA hB hb
  obtain ⟨g,hg,herr⟩ := recover A' B' (by positivity : 0 ≤ (Fintype.card (Fin r) : ℝ) * (M + ξ))
      ha ha' hb' htr f (fun x b => by rw [he]; exact hfct x b) smooth
  have h := hs g hg _ herr
  rw [Fintype.card_fin, neg_mul, Real.exp_neg] at h
  apply (le_div_iff₀ (Real.exp_pos (c * d))).mp
  rw [div_eq_mul_inv]
  linarith

theorem rank_sqrt_from_smoothing {r : ℕ} {ξ c C δ M : ℝ} {f : Word ι → ℝ}
    (hξ : 0 ≤ ξ) (hM : 0 ≤ M) (hp : 0 < C * (M + ξ)) (hf : ∀ z, f z ≤ M)
    (hs : Separated d f δ) (hfac : ApproxPSD r f ξ)
    (smooth : Smooth ι (Fin r) d (C * r * Real.exp (-c * d))) :
    Real.sqrt ((δ - ξ) * Real.exp (c * d) / (C * (M + ξ))) ≤ (r : ℝ) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_⟩
  linarith [rank_from_smoothing hξ hM hf hs hfac smooth]

end SOSLift
