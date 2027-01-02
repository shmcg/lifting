module

public import Lifting.PHCC.Central
public import Lifting.PHCC.Fourier
public import Lifting.PHCC.ListLower
public import Lifting.PHCC.Query
public import Lifting.PHCC.QueryDegree

/-! Symmetric lifts, the two-prime criterion, and the AND classification. -/

@[expose] public section

namespace PHCC
open Filter
variable {X Y : Type} [Fintype X] {p s : ℕ} {g : X → Y → Bool}

theorem degree_of_query_at (hp : p.Prime) {N : ℕ → ℕ} {F : ℕ → ℕ → Bool}
    (h : AtQuery N F p) : AtDegree N F p := by
  obtain ⟨d,b,hb,hc⟩ := h
  have hdeg : PL (fun n => ((p-1)*(2+d*(b n+1)+1))^d) :=
    ((PL.const (p-1)).mul (((PL.const 2).add
      ((PL.const d).mul (hb.add (PL.const 1)))).add (PL.const 1))).pow d
  refine ⟨_, hdeg, ?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := qc_degree hp 2 hn
  exact ⟨Ω, hΩ, hne, P, hP, fun z =>
    (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans (he z)⟩

theorem degree_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) :
    QRect p g F ↔ ∀ r < s, AtDegree (partLength s r) (partProfile F s r) p := by
  rw [modular_classification hg hs hx hp geo, interleave hs hp F]
  have hN (r n : ℕ) : partLength s r n ≤ n :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  exact ⟨fun h r hr => degree_of_query_at hp (query_of_period_at hp (hN r) (h r hr)),
    fun h r hr => degree_necessary_at hp geo (hN r) (h r hr)⟩

theorem ordinary_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) :
    QRect p g F ↔ ∀ r < s, AtQuery (partLength s r) (partProfile F s r) p := by
  have hN (r n : ℕ) : partLength s r n ≤ n :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  constructor
  · rw [modular_classification hg hs hx hp geo, interleave hs hp F]
    exact fun h r hr => query_of_period_at hp (hN r) (h r hr)
  · exact fun h => (degree_classification hg hs hx hp geo F).mpr
      (fun r hr => degree_of_query_at hp (h r hr))

theorem and_degree_iff (hp : p.Prime) (geo : Geometry p) (F : ℕ → ℕ → Bool) :
    QRect p Bool.and F ↔ PLDegree p F := by
  constructor
  · intro h
    obtain ⟨d,b,hb,hc⟩ := (query_mod_lifting hp geo).mpr h
    exact qc_to_pldegree hp F b hb d hc
  · intro h
    exact (modular_classification and_dep (.inl rfl) and_type hp geo F).mpr
      (degree_necessary hp geo h)

theorem two_prime_criterion (geo2 : Geometry 2) (geo3 : Geometry 3) (F : ℕ → ℕ → Bool) :
    intersection F ∈ PHcc ↔ PLDegree 2 F ∧ PLDegree 3 F := by
  constructor
  · intro h
    exact ⟨(and_degree_iff Nat.prime_two geo2 F).mp (allow_mod 2 h),
      (and_degree_iff Nat.prime_three geo3 F).mp (allow_mod 3 h)⟩
  · rintro ⟨h2,h3⟩
    exact (intersection_iff geo2 geo3 F).mpr (intersect_periods (by decide)
      (degree_necessary Nat.prime_two geo2 h2) (degree_necessary Nat.prime_three geo3 h3))

end PHCC

namespace PHCC
open Filter

/-- The two classifications of Theorem 2, with both size bounds made explicit. -/
theorem symmetric_lifts {X Y : Type} [Fintype X] {g : X → Y → Bool}
    (hg : DependsOnBoth g) {s p : ℕ} (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime)
    (geo2 : Geometry 2) (geo3 : Geometry 3) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) :
    (QRect 0 g F ↔ PolyRect 0 g F) ∧ (PolyRect 0 g F ↔ ShortPeriod F s) ∧
    (QRect p g F ↔ PrimePeriod F s p) := by
  have h := polynomial_classification hg hs hx geo2 geo3 F
  exact ⟨(ph_classification hg hs hx geo2 geo3 F).trans h.symm, h,
    modular_classification hg hs hx hp geo F⟩

/-- The abstract's first equivalence, followed by the spectral test. -/
theorem intersection_classification (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    (intersection F ∈ PHcc ↔ PolyQuery 0 F) ∧
    (intersection F ∈ PHcc ↔ ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop,
      (2:ℚ)^n * (∑ S : Finset (Fin n), (S.card : ℚ) * (Influence.walsh (F n) S)^2) ≤
        (2:ℚ)^(b n)) := by
  refine ⟨(query_ph_lifting geo2 geo3).symm,
    (sensitivity_classification and_dep (.inl rfl) and_type geo2 geo3 F).trans ?_⟩
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  exact eventually_congr ((eventually_ge_atTop 1).mono fun n hn => by
    rw [Influence.sensitivity_walsh_one (F n) hn])

/-- The abstract's modular equivalence for intersection. -/
theorem intersection_modular {p : ℕ} (hp : p.Prime) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) :
    (QRect p Bool.and F ↔ QQuery p F) ∧ (QRect p Bool.and F ↔ PLDegree p F) :=
  ⟨(query_mod_lifting hp geo).symm, and_degree_iff hp geo F⟩

end PHCC
