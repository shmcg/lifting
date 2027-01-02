module

public import Lifting.PHCC.Classification
public import Lifting.PHCC.ModularLower
public import Lifting.PHCC.ModularUpper
public import Lifting.PHCC.ProbRank

@[expose] public section

/-! Polynomial-size modular circuits and the probabilistic rank criterion. -/
namespace PHCC
open Filter

variable {X Y : Type} [Fintype X] {g : X → Y → Bool} {p s : ℕ}

theorem poly_mod_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) : PolyRect p g F ↔ PolyNormal F s p :=
  ⟨poly_mod_necessary hg hs hx hp geo, poly_mod_sufficient hs hx.mp hp⟩

variable [Fintype Y] [Fact p.Prime]

theorem rank_necessary (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo : Geometry p)
    {F : ℕ → ℕ → Bool} (h : PLRank p g F) : PrimePeriod F s p := by
  obtain ⟨d,hd,hP⟩ := h
  have hB := ((PL.const 108).mul (((PL.base.add (PL.const 32)).add (PL.const 1)).pow 2)).mul
    (hd.add (PL.const 3))
  apply period_of_lists hg hs hx Fact.out geo id F _ hB
  intro K _ _ _
  filter_upwards [hP] with n hn
  obtain ⟨Ω,hf,hnon,P,hG,he⟩ := hn
  intro I _ r c
  exact rank_sim K p (f:=Lift g (F n) n) P hG he (Nat.log 2 n + 2 + 32) r c

theorem rank_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo : Geometry p) (F : ℕ → ℕ → Bool) :
    QRect p g F ↔ PLRank p g F := by
  constructor
  · rintro ⟨d,b,hb,hc⟩
    exact rc_to_plrank g F b hb d hc
  · intro h
    exact (modular_classification hg hs hx Fact.out geo F).mpr (rank_necessary hg hs hx geo h)

/-- Section 6. All four qualitative formulations with the same prime. -/
theorem degree_rank_circuits (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo : Geometry p) (F : ℕ → ℕ → Bool) :
    (QRect p g F ↔ PLRank p g F) ∧
    (QRect p g F ↔ ∀ r < s, AtDegree (partLength s r) (partProfile F s r) p) ∧
    (QRect p g F ↔ ∀ r < s, AtQuery (partLength s r) (partProfile F s r) p) :=
  ⟨rank_classification hg hs hx geo F, degree_classification hg hs hx Fact.out geo F,
   ordinary_classification hg hs hx Fact.out geo F⟩

end PHCC
