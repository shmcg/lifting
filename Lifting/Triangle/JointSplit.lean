module

public import Lifting.Triangle.Simulation
public import Lifting.Index.ComparisonSplit
public import Lifting.Index.SeedList
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A common encoding for a family of comparison trees

Each tree uses at most 2k comparisons. Budget 3k in the representative
lemma. The extra k pays for both the union over vertices and the factor
2^k lost by restricting to reserved rows and columns at each vertex.

The conclusion works for arbitrary reserved sets satisfying the mass
conditions. It gives a witness in their product, for transfer of jumps,
and a rectangle valid for recovery of an answer, while the column
representatives may depend on the seed and the smaller column.
-/

namespace TriangleLift
open Finset Cslib.Communication Cslib.Communication.Lifting
open Cslib.Logic.PL.StabbingPlanes

variable {X Y Z J : Type} {U W : J → Type} {s k j : ℕ}

private theorem family_cost {T : Type} [DecidableEq T] (hs : s ≤ 2^k)
    (F : Fin s → Finset T)
    (hF : ∀ v, ((F v).card : ℝ) ≤ (257/128 : ℝ)^j * 256^(2*k)) :
    ((univ.biUnion F).card : ℝ) ≤ (257/128 : ℝ)^j * 256^(3*k) := by
  have hs' : (s : ℝ) ≤ 256^k := by
    exact_mod_cast hs.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 256) k)
  calc
    _ ≤ ((∑ v, (F v).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _ : Fin s, (257/128 : ℝ)^j * 256^(2*k) := by
      rw [Nat.cast_sum]
      exact sum_le_sum (fun v _ => hF v)
    _ = ((257/128 : ℝ)^j * 256^(2*k)) * s := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      rw [show 3*k = 2*k+k by omega, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hs' (by positivity)

private theorem row_cost {a b : ℕ} (hm : a ≤ b * 2^k) (j : ℕ) :
    (127/128 : ℝ)^j * (1/128 : ℝ)^(3*k) * a ≤
      (127/128 : ℝ)^j * (1/128 : ℝ)^(2*k) * b := by
  have ha : (a : ℝ) ≤ b * (2:ℝ)^k := by exact_mod_cast hm
  have h : (1/128 : ℝ)^k * a ≤ b := by
    calc
      _ ≤ (1/128 : ℝ)^k * ((b : ℝ) * 2^k) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = (b : ℝ) * ((1/128 : ℝ) * 2)^k := by rw [mul_pow, mul_left_comm]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [show 3*k = 2*k+k by omega, pow_add, ← mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem retained_nonempty {T : Type} {A B : Finset T}
    (hA : A.Nonempty) (h : A.card ≤ B.card * 2^k) : 0 < B.card := by
  exact Nat.pos_of_ne_zero fun he => by
    rw [he, zero_mul] at h
    exact (card_pos.mpr hA).not_ge h

/-- Choose one coordinate set, seed map and pool of representatives.
For each vertex the bit simulation may start with any sufficiently large
subsets A and B chosen separately by the players. The last implication
is used only when the output denotes a terminal answer. -/
theorem split_blocks [Fintype X] [DecidableEq X]
    {R : X → Y → Z → Prop} {Q : ∀ i, U i → W i → Z → Prop} {ok : J → Prop}
    {O : Type} (p : Fin s → RealProtocol X Y O) (hp : ∀ v, (p v).depth ≤ 2*k)
    (hs : s ≤ 2^k) (hdiv : 2^(210*(3*k)) ∣ Fintype.card X)
    (hne : ∀ i, Nonempty (U i)) (reps : Representatives R Q ok (3*k)) :
    ∃ (i : J) (N : ℕ) (seed : U i → Fin N) (S : U i → Finset X) (V : Fin N → W i → Finset Y),
      ok i ∧ (∀ x, (S x).Nonempty) ∧ (∀ n y, (V n y).Nonempty) ∧
      ∀ (v : Fin s) (A : U i → Finset X) (B : Fin N → W i → Finset Y),
        (∀ x, A x ⊆ S x) → (∀ x, (S x).card ≤ (A x).card * 2^k) →
        (∀ n y, B n y ⊆ V n y) → (∀ n y, (V n y).card ≤ (B n y).card * 2^k) →
        ∃ q : Protocol (U i) (W i) O, q.depth ≤ 9759*k ∧ ∀ x y,
          (∃ a ∈ A x, ∃ b ∈ B (seed x) y, (p v).run a b = q.run x y) ∧
          (∀ z, (∀ a b, (p v).run a b = q.run x y → R a b z) → Q i x y z) := by
  let j := 210 * (3*k)
  have hj : 2^j ∣ (univ : Finset X).card := by rwa [card_univ]
  choose L H t hl hL hH ht run using fun v =>
    exists_balanced_comparison_split (p v) (hp v) univ hj
  have cutoff (T) (hT : T ∈ univ.biUnion L) : T.card * 2^j = Fintype.card X := by
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hT
    exact (hL v _ hv).trans card_univ
  obtain ⟨i,N,seed,S,V,hi,hN,hS,hV,light,hit⟩ :=
    reps _ _ (family_cost hs L hl) cutoff (family_cost hs H hH)
  refine ⟨i,N,seed,S,V,hi,hS,hV,?_⟩
  intro v A B subA massA subB massB
  let q' (n : Fin N) := (t v).comap A (B n)
  have : Nonempty (Fin N) := (hne i).map seed
  obtain ⟨q,hq,eq⟩ := Protocol.exists_aliceSelect seed q' (d := 2*j)
    (fun _ => by simpa only [q', Protocol.depth_comap] using ht v)
  refine ⟨q, ?_, fun x y => ?_⟩
  · rw [Fintype.card_fin] at hq
    have hn := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hN
    unfold j at hq
    omega
  · have hlight (T) (hT : T ∈ L v) :
        ((A x ∩ T).card : ℝ) < (127/128 : ℝ)^j * (1/128 : ℝ)^(2*k) * (A x).card := by
      have hsub : (A x ∩ T).card ≤ (S x ∩ T).card :=
        card_le_card (inter_subset_inter_right (subA x))
      exact lt_of_le_of_lt (Nat.cast_le.mpr hsub)
        ((light x T (mem_biUnion.mpr ⟨v,mem_univ _,hT⟩)).trans_le (row_cost (massA x) j))
    have hA := retained_nonempty (hS x) (massA x)
    have hB := retained_nonempty (hV (seed x) y) (massB (seed x) y)
    obtain ⟨T,hT,D,_,_,subD,massD,dense,sound⟩ :=
      run v (A x) (subset_univ _) hA hlight _ hB
    rw [eq, show (q' (seed x)).run x y = (t v).run (A x) (B (seed x) y) from
      Protocol.run_comap _ _ _ _ _]
    constructor
    · have hpos : (0:ℝ) < ((A x ∩ T).card : ℝ) := lt_of_lt_of_le (by positivity) dense
      obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
      obtain ⟨b,hb⟩ := card_pos.mp (retained_nonempty (card_pos.mp hB) massD)
      exact ⟨a,(mem_inter.mp ha).1,b,subD hb,sound a (mem_inter.mp ha).2 b hb⟩
    · intro z hz
      refine hit x y T (mem_biUnion.mpr ⟨v,mem_univ _,hT⟩) ?_
        D (subD.trans (subB _ _)) ?_ z (fun a ha b hb => hz a b (sound a ha b hb))
      · exact (row_cost (massA x) j).trans (dense.trans
          (Nat.cast_le.mpr (card_le_card (inter_subset_inter_right (subA x)))))
      · rw [show 3*k = 2*k+k by omega, pow_add, ← Nat.mul_assoc]
        exact (massB _ _).trans (Nat.mul_le_mul_right _ massD)

end TriangleLift
