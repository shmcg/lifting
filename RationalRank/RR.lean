import RR.Simulate
import RR.Sharp
import RR.SharpBound
import RR.Rational
import RR.Intervals
import RR.Load
import RR.Fractional

/-!
# Rational rank for AND functions

The main result is `RR.rationalRankAND`. The input is any Boolean function
on subsets of a finite type. The rank is the least common upper bound on
the complex ranks of a pair of matrices with the prescribed supports.
`RR.ofComplex` is the version accepting a pair of matrices directly.
-/
namespace RR

open Cslib Cslib.BitString Cslib.Communication Finset
open scoped ENat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool} {K R : ℕ}

/-- AND decision tree depth in the CSLib-frontier model. -/
noncomputable def adt (f : Finset ι → Bool) : ℕ :=
  AndDecisionTree.complexity (fun x : ι → Bool => f (supportEquiv x))

/-- Common support rank upper bound for the two colors of the intersection lift. -/
def HasRank (f : Finset ι → Bool) (R : ℕ) : Prop :=
  ∃ M : Bool → Matrix (Finset ι) (Finset ι) ℂ,
    (∀ c X Y, M c X Y ≠ 0 ↔ f (X ∩ Y) = c) ∧ ∀ c, (M c).rank ≤ R

private lemma hasRank_exists (f : Finset ι → Bool) : ∃ R, HasRank f R := by
  let M : Bool → Matrix (Finset ι) (Finset ι) ℂ :=
    fun c X Y => if f (X ∩ Y) = c then 1 else 0
  exact ⟨Fintype.card (Finset ι), M, fun c X Y => by simp [M],
    fun c => (M c).rank_le_card_width⟩

/-- The least simultaneous support rank, as in the short paper. -/
noncomputable def rationalRank (f : Finset ι → Bool) : ℕ := by
  classical exact Nat.find (hasRank_exists f)

theorem rank_spec (f : Finset ι → Bool) : HasRank f (rationalRank f) := by
  classical exact Nat.find_spec (hasRank_exists f)

theorem rank_minimal (h : HasRank f R) : rationalRank f ≤ R := by
  classical exact Nat.find_min' (hasRank_exists f) h

/-- Budget for the complete argument. The two bounds hold simultaneously. -/
def budget (K : ℕ) : ℕ :=
  min (2^117 * (K+1)^27) (2^207 * (K+1)^21 * (Nat.clog 2 (K+1)+1)^6)

/-- The factor two accounts for passing from complex to real support matrices. -/
def rankBits (R : ℕ) := Nat.clog 2 (2*R)

/-- The simulation itself works over any field. -/
theorem fieldSimulation {𝔽 : Type} [Field 𝔽] {b β : ℕ} (w : Witness 𝔽 f K)
    (hb : PackBound f b) (hβ : 0 < β) (hl : Load f β) :
    adt f ≤ 2^9 * β^2 * (b+1)^2 * (K+1)^3 :=
  (simulate w hb hβ hl).trans (depthBound_le_poly K b hβ)

open Cslib.QueryComplexity in
/-- The field-independent tree estimate in CSLib's sensitivity measures. -/
theorem sensitivitySimulation {𝔽 : Type} [Field 𝔽] {n : ℕ}
    {g : Finset (Fin n) → Bool} (w : Witness 𝔽 g K) :
    let h : BooleanFunction n := fun x => g (supportEquiv x)
    adt g ≤ 2^9 * (max 1 ⌈fractionalMonotoneBlockSensitivity h⌉₊)^2 *
      (monotoneBlockSensitivity h + 1)^2 * (K+1)^3 := by
  let h : BooleanFunction n := fun x => g (supportEquiv x)
  apply fieldSimulation (b := monotoneBlockSensitivity h)
    (β := max 1 ⌈fractionalMonotoneBlockSensitivity h⌉₊) w
  · exact (pack_iff g).mpr le_rfl
  · omega
  · apply (load_iff g).mpr
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem depth_of_packing {𝔽 : Type} [Field 𝔽] {b : ℕ} (w : Witness 𝔽 f K)
    (hb : PackBound f b) : adt f ≤ depthBound K b (loadMax b) :=
  simulate w hb (by unfold loadMax; positivity) (load_of_pack hb)

/-- The short proof only uses the disjoint packing estimate. -/
theorem short (w : Witness ℝ f K) : adt f ≤ 2^117 * (K+1)^27 :=
  (depth_of_packing (b := packMax K) w (pack_of_witness w)).trans (depthBound_le K)

/-- The refined proof uses overlapping maximal supports. -/
theorem sharp (w : Witness ℝ f K) :
    adt f ≤ 2^207 * (K+1)^21 * (Nat.clog 2 (K+1)+1)^6 :=
  (depth_of_packing (b := sharpPack K) w (pack_of_witness_sharp w)).trans (depthBound_sharp K)

theorem ofReal (w : Witness ℝ f K) : adt f ≤ budget K := le_min (short w) (sharp w)

/-- A dimension-free upper bound from two complex support matrices. -/
theorem ofComplex (M : Bool → Matrix (Finset ι) (Finset ι) ℂ)
    (spec : ∀ c X Y, M c X Y ≠ 0 ↔ f (X ∩ Y) = c) (bd : ∀ c, (M c).rank ≤ R) :
    adt f ≤ budget (rankBits R) := by
  obtain ⟨w⟩ := real_witness M spec bd (Nat.le_pow_clog (b := 2) (by decide) _)
  exact ofReal w

/-- The rank bound with no hypotheses on the Boolean function. -/
theorem rationalRankAND (f : Finset ι → Bool) :
    adt f ≤ budget (rankBits (rationalRank f)) := by
  obtain ⟨M,hs,hr⟩ := rank_spec f
  exact ofComplex M hs hr

/-- Matrix quotient formulation, with the sum of the two ranks as parameter. -/
theorem ofQuotient (P Q : Matrix (Finset ι) (Finset ι) ℂ)
    (hne : ∀ X Y, Q X Y ≠ 0)
    (he : ∀ X Y, P X Y / Q X Y = if f (X ∩ Y) then 1 else 0) :
    adt f ≤ budget (rankBits (P.rank + Q.rank)) := by
  obtain ⟨w⟩ := complex_rational_rank_witness P Q hne he (Nat.le_pow_clog (b := 2) (by decide) _)
  exact ofReal w

/-- Rational sparsity formulation, with the two monomial counts added. -/
theorem ofRationalSparsity (S T : Finset (Finset ι)) (p q : Finset ι → ℂ)
    (hne : ∀ X, sparseValue T q X ≠ 0)
    (he : ∀ X, sparseValue S p X / sparseValue T q X = if f X then 1 else 0) :
    adt f ≤ budget (rankBits (S.card + T.card)) := by
  obtain ⟨w⟩ := complex_rational_sparse_witness S T p q hne he (Nat.le_pow_clog (b := 2) (by decide) _)
  exact ofReal w

section Consequences
variable (f : Finset ι → Bool)

/-- An actual tree with the claimed depth exists for every Boolean function. -/
theorem rankTree :
    ∃ t : AndDecisionTree ι Bool, (∀ x, t.eval x = f (supportEquiv x)) ∧
      t.depth ≤ budget (rankBits (rationalRank f)) := by
  obtain ⟨t, ht, hdepth⟩ :=
    AndDecisionTree.exists_computes_complexity (fun x : ι → Bool => f (supportEquiv x))
  exact ⟨t, ht, hdepth.trans (rationalRankAND f)⟩

/-- The same small set of lower endpoints works simultaneously for every input. -/
theorem rankIntervals :
    ∃ L : Finset (Finset ι), L.card ≤ 2 ^ budget (rankBits (rationalRank f)) ∧
      ∀ X, ∃ T ∈ L, T ⊆ X ∧ ∀ Z, T ⊆ Z → Z ⊆ X → f Z = f X :=
  intervalCover (f := f) (rationalRankAND f)

/-- The monochromatic interval conclusion under an arbitrary probability mass function. -/
theorem rankHeavyInterval (μ : Finset ι → ℝ) (hμ : ∀ X, 0 ≤ μ X) (h1 : ∑ X, μ X = 1) :
    ∃ T, ((2 : ℝ) ^ budget (rankBits (rationalRank f)))⁻¹ ≤
      ∑ X ∈ covered f T, μ X :=
  heavyInterval (f := f) (rationalRankAND f) μ hμ h1

/-- Deterministic communication complexity of the intersection lift. -/
theorem rankCommunication :
    Protocol.ecomplexityFun (fun X Y : Finset ι => f (X ∩ Y)) ≤
      ((2 * budget (rankBits (rationalRank f)) : ℕ) : ℕ∞) :=
  communication (f := f) (rationalRankAND f)

/-- Explicit protocol existence, independent of the infimum convention. -/
theorem rankProtocol :
    ∃ p : Protocol (Finset ι) (Finset ι) Bool, p.run = (fun X Y => f (X ∩ Y)) ∧
      p.depth ≤ 2 * budget (rankBits (rationalRank f)) :=
  Protocol.ecomplexityFun_le_iff.mp (rankCommunication f)

/-- The ordinary real multilinear sparsity bound. -/
theorem rankMonomials :
    (monomialSupport (fun x : ι → Bool => bitVal ℝ (f (supportEquiv x)))).card ≤
      3 ^ budget (rankBits (rationalRank f)) :=
  monomialCount (f := f) (rationalRankAND f)

end Consequences
end RR
