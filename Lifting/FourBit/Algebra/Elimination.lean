module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Abel

/-! Weighted elimination over any field, with arbitrary real prices. -/

@[expose] public section
noncomputable section
open Finset

namespace FourBit.Algebra

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

/-- Remove the most expensive offered vector first. All lower-price offers
are projected away from its pivot. No ordering on the field is required. -/
theorem eliminate (μ : I → ℝ) (e : I → V) (b : I → V →ₗ[K] K)
    (diag : ∀ i, b i (e i) = 1) (off : ∀ i j, i ≠ j → b i (e j) = 0)
    (price : J → ℝ) (hp : ∀ j, 0 ≤ price j)
    (s : Finset J) (v : J → V) :
    ∃ (a : I → ℝ) (L : I → V →ₗ[K] K), (∀ i, 0 ≤ a i) ∧
      ∑ i, a i ≤ ∑ j ∈ s, price j ∧ (∀ i, L i (e i) = 1) ∧
      (∀ i x, (∀ k, μ k ≤ μ i → b k x = 0) → L i x = 0) ∧
      ∀ i j, j ∈ s → L i (v j) ≠ 0 → price j ≤ a i := by
  classical
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj, hjmax⟩ := s.exists_max_image price hs
      have hsub := erase_ssubset hj
      let A := univ.filter (fun i => b i (v j) ≠ 0)
      by_cases hn : A.Nonempty
      · obtain ⟨i, hi, hmin⟩ := A.exists_min_image μ hn
        have hbi := (mem_filter.mp hi).2
        have hzero : ∀ k, μ k < μ i → b k (v j) = 0 := by
          intro k hk
          by_contra h
          exact (not_le.mpr hk) (hmin k (mem_filter.mpr ⟨mem_univ _, h⟩))
        let P : V →ₗ[K] V :=
          { toFun := fun x => x - (b i x / b i (v j)) • v j
            map_add' := by
              intro x y
              simp only [map_add, add_div, add_smul]
              abel
            map_smul' := by
              intro c x
              simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_div_assoc, mul_smul,
                smul_sub] }
        have hP : P (v j) = 0 := by
          change v j - (b i (v j) / b i (v j)) • v j = 0
          rw [div_self hbi, one_smul, sub_self]
        obtain ⟨a, L, ha, hcost, hdiag, htri, hkill⟩ :=
          ih _ hsub (fun r => P (v r))
        refine ⟨fun k => a k + if k = i then price j else 0,
          fun k => if k = i then b k else (L k).comp P, ?_, ?_, ?_, ?_, ?_⟩
        · intro k
          dsimp only
          split <;> exact add_nonneg (ha _) (by first | apply hp | exact le_rfl)
        · rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ i)]
          exact (add_le_add hcost (le_refl (price j))).trans_eq (sum_erase_add _ _ hj)
        · intro k
          dsimp only
          split
          · exact diag _
          · next h =>
            have eq : P (e k) = e k := by
              change e k - (b i (e k) / b i (v j)) • v j = e k
              rw [off i k (Ne.symm h), zero_div, zero_smul, sub_zero]
            rw [LinearMap.comp_apply, eq, hdiag]
        · intro k x hx
          dsimp only
          split
          · exact hx _ le_rfl
          · rw [LinearMap.comp_apply]
            apply htri
            intro r hr
            change b r (x - (b i x / b i (v j)) • v j) = 0
            rw [map_sub, hx r hr, map_smul]
            rcases le_or_gt (μ i) (μ k) with h|h
            · rw [hx i h, zero_div, zero_smul, sub_zero]
            · rw [hzero _ (hr.trans_lt h), smul_zero, sub_zero]
        · intro k r hr
          dsimp only
          split
          · intro _
            exact (hjmax r hr).trans (le_add_of_nonneg_left (ha _))
          · intro h
            rw [add_zero]
            apply hkill k r _ h
            refine mem_erase.mpr ⟨?_, hr⟩
            rintro rfl
            exact h (by rw [LinearMap.comp_apply, hP, map_zero])
      · obtain ⟨a, L, ha, hcost, hdiag, htri, hkill⟩ := ih _ hsub v
        refine ⟨a, L, ha, ?_, hdiag, htri, ?_⟩
        · exact hcost.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            (fun i _ _ => hp i))
        · intro k r hr h
          apply hkill k r _ h
          refine mem_erase.mpr ⟨?_, hr⟩
          rintro rfl
          apply h
          apply htri
          intro i _
          by_contra hi
          exact hn ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨fun _ => 0, b, fun _ => le_rfl, by simp, diag,
        fun i x hx => hx i le_rfl, by simp⟩

end FourBit.Algebra
