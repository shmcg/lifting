module

public import Lifting.Triangle.Buckets
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Simultaneous row tests for a triangle DAG

One family tests the possible losses from rounding. A second family collects
the upper tails for the public levels. Both fit the same representative bound,
since the union is taken over vertices rather than over paths to vertices.
-/

open Finset
namespace TriangleLift

private theorem family_bound {X : Type*} [DecidableEq X] {s c j : ℕ}
    (hs : s ≤ 2^c) (F : Fin s → Finset X) (hF : ∀ v, (F v).card ≤ 2^j) :
    ((univ.biUnion F).card : ℝ) ≤ (257/128 : ℝ)^j * 256^c := by
  have hc := card_biUnion_le_card_mul univ F (2^j) (fun v _ => hF v)
  rw [card_univ, Fintype.card_fin, Nat.mul_comm] at hc
  have hb : ((univ.biUnion F).card : ℝ) ≤ ((2^j * 2^c : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hc.trans (Nat.mul_le_mul_left _ hs))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hb
  exact hb.trans (mul_le_mul
    (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) c) (by positivity) (by positivity))

open scoped Classical in
/-- Public levels and two small families of tests for all vertices. When
a set of representatives passes every loss test, it satisfies the row-cost
hypothesis of simultaneous rounding at each vertex. -/
theorem families {X : Type} [Fintype X] [DecidableEq X] {s c : ℕ} (a : Fin s → X → ℝ)
    (_hc : 1 ≤ c) (hs : s ≤ 2^c) (hdiv : 2^(210*c) ∣ Fintype.card X) :
    let j := 210*c
    let u := (127/128 : ℝ)^j * (1/128 : ℝ)^c
    ∃ (L H : Finset (Finset X)) (K : Fin s → Finset ℝ) (level : Fin s → X → ℝ),
      (L.card : ℝ) ≤ (257/128 : ℝ)^j * 256^c ∧
      (∀ T ∈ L, T.card * 2^j = Fintype.card X) ∧
      (H.card : ℝ) ≤ (257/128 : ℝ)^j * 256^c ∧
      (∀ v, (K v).card ≤ 2^j) ∧
      (∀ v x, level v x ∈ K v) ∧
      (∀ v x, level v x ≤ a v x) ∧
      (∀ v x, ∃ y, a v y = level v x) ∧
      (∀ v t, t ∈ K v → (univ.filter fun x => t ≤ a v x) ∈ H) ∧
      (∀ S : Finset X, (∀ T ∈ L, ((S ∩ T).card : ℝ) < u * S.card) →
        ∀ v x, ((S.filter fun y => level v x < a v y ∧ a v y ≤ a v x).card : ℝ)
          ≤ u * S.card) := by
  intro j u
  have hd : 2^j ∣ (univ : Finset X).card := by rwa [card_univ]
  choose L K level hL hsize hK h using
    fun v => buckets (a v) univ (2^j) (by positivity) hd
  let H (v : Fin s) := (K v).image fun t => univ.filter fun x => t ≤ a v x
  have hH (v) : (H v).card ≤ 2^j := card_image_le.trans (hK v)
  refine ⟨univ.biUnion L, univ.biUnion H, K, level, family_bound hs L hL, ?_,
    family_bound hs H hH, hK, fun v x => (h v x (mem_univ _)).1,
    fun v x => (h v x (mem_univ _)).2.1, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hT
    exact (hsize v T hv).2.trans card_univ
  · intro v x
    obtain ⟨y, _, hy⟩ := (h v x (mem_univ _)).2.2.1
    exact ⟨y, hy⟩
  · intro v t ht
    exact mem_biUnion.mpr ⟨v, mem_univ _, mem_image_of_mem _ ht⟩
  · intro S hS v x
    obtain ⟨T, hT, hsub⟩ := (h v x (mem_univ _)).2.2.2
    refine le_trans ?_ (hS T (mem_biUnion.mpr ⟨v, mem_univ _, hT⟩)).le
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨hyS, hy₁, hy₂⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨hyS, hsub y (mem_univ _) hy₁ hy₂⟩

end TriangleLift
