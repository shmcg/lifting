import PCProof.PCTransfer
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A witness for a bad read set

We use alternating sums on faces in place of explicit multilinear
coefficients. On a face this is its highest coefficient, up to the
constant sign contributed by fixed zero bits. This formulation keeps
the cutoff meaningful even when its complementary degree is negative.
Everything works over any field, including characteristic two.
-/

namespace PCAll
open PCL Finset
open scoped Classical
noncomputable section

variable {I K : Type} [Fintype I] [Field K] {D r : ℕ}

def parityWeight (K : Type) [Field K] (z : I → Bool) : K :=
  (-1 : K)^((univ.filter fun i => z i = false).card)

theorem parity_square (z : I → Bool) :
    parityWeight K z * parityWeight K z = 1 := by
  unfold parityWeight
  rw [← mul_pow]
  simp

/-- The pairing of any test with a signed witness. -/
def test (f : (I → Bool) → K) : ((I → Bool) → K) →ₗ[K] K where
  toFun g := ∑ z, g z * (parityWeight K z * f z)
  map_add' g h := by simp [add_mul,sum_add_distrib]
  map_smul' c g := by simp [mul_assoc,mul_sum]

theorem test_mul (f g h : (I → Bool) → K) : test (f * g) h = test f (g * h) := by
  change (∑ z, _ * (_ * _)) = ∑ z, _ * (_ * _)
  apply sum_congr rfl
  intro z _
  simp only [Pi.mul_apply]
  ring

/-- Alternating sum over a subcube. -/
def difference (f : (I → Bool) → K) (p : Term I) : K := test f (ind K p)

theorem difference_eq (f : (I → Bool) → K) (p : Term I) :
    difference f p = ∑ z, if Fits p z then parityWeight K z * f z else 0 := by
  change (∑ z, ind K p z * (parityWeight K z * f z)) = _
  apply sum_congr rfl
  intro z _
  simp [ind,cube,Fits]

/-- The local degree bound in face form. If `D` is at least the number
of variables then even the singleton faces have zero sum. -/
def LocalZeros (D : ℕ) (L : Set (Term I)) (f : (I → Bool) → K) : Prop :=
  ∀ p ∈ L, ∀ a : Term I, Refines a p → a.1.card ≤ D → difference f a = 0

theorem localZeros_iff {L : Set (Term I)} {f : (I → Bool) → K} :
    LocalZeros D L f ↔ spanTerms K D L ≤ LinearMap.ker (test f) := by
  rw [spanTerms,Submodule.span_le]
  constructor
  · rintro h _ ⟨p,hp,a,ha,sa,rfl⟩
    exact LinearMap.mem_ker.mpr (h p hp a ha sa)
  · intro h p hp a ha sa
    exact LinearMap.mem_ker.mp (h ⟨p,hp,a,ha,sa,rfl⟩)

private def point (K : Type) [Field K] (z : I → Bool) : (I → Bool) → K :=
  fun w => if z = w then 1 else 0

private theorem eval_sum (g : (I → Bool) → K) :
    ∑ z, g z • point K z = g := by
  funext w
  simp [sum_apply, point]

/-- Signed evaluation expresses every linear functional. -/
theorem represent (ℓ : ((I → Bool) → K) →ₗ[K] K) :
    ∃ f, test f = ℓ := by
  refine ⟨fun z => parityWeight K z * ℓ (point K z), ?_⟩
  apply LinearMap.ext
  intro g
  change (∑ z, g z * (parityWeight K z * (parityWeight K z * ℓ (point K z)))) = ℓ g
  simp only [← mul_assoc (parityWeight K _),parity_square,one_mul]
  calc
    _ = ℓ (∑ z, g z • point K z) := by simp [map_sum]
    _ = ℓ g := by rw [eval_sum]

/-- Exact separation criterion for failure of a projected span request. -/
theorem failed_iff {p : Term I} {L : Set (Term I)} :
    ind K p ∉ spanTerms K D L ↔
    ∃ f : (I → Bool) → K, LocalZeros D L f ∧ difference f p = 1 := by
  constructor
  · intro bad
    obtain ⟨ℓ,hℓ,hp⟩ := Submodule.exists_le_ker_of_notMem bad
    obtain ⟨f,hf⟩ := represent ((ℓ (ind K p))⁻¹ • ℓ)
    refine ⟨f, localZeros_iff.mpr ?_, ?_⟩
    · rw [hf]
      intro g hg
      rw [LinearMap.mem_ker,LinearMap.smul_apply,LinearMap.mem_ker.mp (hp hg),smul_zero]
    · rw [difference,hf,LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hℓ]
  · rintro ⟨f,h,hp⟩ hc
    exact one_ne_zero (hp.symm.trans (LinearMap.mem_ker.mp (localZeros_iff.mp h hc)))

variable [DecidableEq I]

omit [Fintype I] in
/-- Multiplying by a parent indicator adds at most its width to the
number of pins in a test. Inconsistent intersections give zero. -/
theorem intersection_in_span {p a b : Term I} {L : Set (Term I)}
    (ha : a ∈ L) (hb : Refines b a) (hs : p.1.card + b.1.card ≤ D) :
    ind K p * ind K b ∈ spanTerms K D L := by
  by_cases he : ∃ z, Fits p z ∧ Fits b z
  · obtain ⟨z,zp,zb⟩ := he
    apply Submodule.subset_span
    refine ⟨a,ha,(p.1 ∪ b.1,z),⟨hb.1.trans subset_union_right,
      fun i hi => (zb i (hb.1 hi)).trans (hb.2 i hi)⟩,(card_union_le _ _).trans hs,?_⟩
    funext y
    have iff' : (∀ i ∈ p.1 ∪ b.1, y i = z i) ↔
        (∀ i ∈ p.1, y i = p.2 i) ∧ (∀ i ∈ b.1, y i = b.2 i) := by
      simp only [forall_mem_union]
      exact ⟨fun H => ⟨fun i hi => (H.1 i hi).trans (zp i hi),
        fun i hi => (H.2 i hi).trans (zb i hi)⟩,
        fun H => ⟨fun i hi => (H.1 i hi).trans (zp i hi).symm,
        fun i hi => (H.2 i hi).trans (zb i hi).symm⟩⟩
    simp only [Pi.mul_apply, ind, cube, iff']
    split_ifs <;> simp_all
  · have hz : ind K p * ind K b = 0 := by
      funext y
      simp only [Pi.mul_apply, ind, cube, Pi.zero_apply]
      split_ifs with h₁ h₂
      · exact (he ⟨y,h₁,h₂⟩).elim
      all_goals simp
    rw [hz]
    exact Submodule.zero_mem _

/-- On failure there is a function supported on the parent with full
alternating sum one, obeying all child tests through codimension D − r. -/
theorem supported_witness {p : Term I} {L : Set (Term I)}
    (bad : ind K p ∉ spanTerms K D L) (hr : p.1.card ≤ r) (hd : r ≤ D) :
    ∃ f : (I → Bool) → K, (∀ z, ¬ Fits p z → f z = 0) ∧
      test f 1 = 1 ∧ LocalZeros (D-r) L f := by
  obtain ⟨f,hf,hp⟩ := failed_iff.mp bad
  refine ⟨f * ind K p,?_,?_,?_⟩
  · intro z hz
    simp [ind,cube,show ¬ ∀ i ∈ p.1, z i = p.2 i from hz]
  · rw [test_mul,mul_one]
    exact hp
  · intro a ha b hb hs
    rw [difference,test_mul]
    exact LinearMap.mem_ker.mp (localZeros_iff.mp hf
      (intersection_in_span ha hb (by omega)))

end
end PCAll
