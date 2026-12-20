import RR.Recover
import RR.Separate

/-!
# Disjoint changes from support witnesses

Collapse the blocks of a disjoint family to individual bits, preserving
intersections. On this restriction the function changes on every singleton.
Recovery gives two disjointly supported polynomials on a quarter of the
coordinates, to which the separation bound applies.
-/

namespace RR
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem collapse_inter {n : ℕ} (W : Finset ι) (A : Fin n → Finset ι)
    (hp : Pairwise fun i j => Disjoint (A i) (A j)) (S T : Finset (Fin n)) :
    W ∪ (S ∩ T).biUnion A = (W ∪ S.biUnion A) ∩ (W ∪ T.biUnion A) := by
  rw [← Finset.union_inter_distrib_left]
  congr 1
  ext a
  simp only [mem_biUnion, mem_inter]
  constructor
  · rintro ⟨i, ⟨hi, hi'⟩, ha⟩
    exact ⟨⟨i, hi, ha⟩, ⟨i, hi', ha⟩⟩
  · rintro ⟨⟨i, hi, ha⟩, ⟨j, hj, ha'⟩⟩
    have he : i = j := hp.eq (Finset.not_disjoint_iff.mpr ⟨a, ha, ha'⟩)
    exact ⟨i, ⟨hi, he ▸ hj⟩, ha⟩

/-- Support witnesses of rank at most 2^K bound the number of pairwise
disjoint changes at every base point. -/
theorem pack_of_witness {f : Finset ι → Bool} {K : ℕ} (w : Witness ℝ f K) :
    PackBound f (8 * (4*K+8)^4 + 4) := by
  intro W n A hc hp
  by_cases h : 4*K+8 ≤ n/4
  · let φ : Finset (Fin n) → Finset ι := fun S => W ∪ S.biUnion A
    have hs (i : Fin n) : (f ∘ φ) {i} ≠ (f ∘ φ) ∅ := by
      simpa [φ] using (hc i).2
    have hm : 4 * (n / 4) ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    obtain ⟨U, V, hU, hV, hd, h0, h1⟩ :=
      recover (w.submatrix φ (collapse_inter W A hp)) hs hm h
    have hb := separate hU hV hd h0 h1
    omega
  · have hpow : 4*K+8 ≤ (4*K+8)^4 := Nat.le_self_pow (by decide) _
    omega

end RR
