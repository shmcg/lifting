import PCProof.LocalDual

/-!
# Extending a vanishing moment by one degree

If a degree-(d−1) line is orthogonal to every test of degree d, then it is
also orthogonal to degree d+1. Either the new character sees no frequency
in the line, or one such frequency lets us replace the test, up to sign,
by a low-degree test. Each replacement involves at most 3d variables.
-/
namespace PCL.TS
open Finset
open scoped symmDiff

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (star : V → Finset I) (charge : V → ZMod 2)

omit [Fintype V] [DecidableEq V] in
lemma sign_parity_eq (S : Finset V) (z : I → Bool) :
    sign (parity star charge S z) = sign (∑ v ∈ S, charge v) * chi (cut star S) z := by
  unfold parity chi
  rw [sign_add]
  congr 2
  rw [← Fintype.sum_ite_mem (cut star S)]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : coeff star S e = 0
  · simp [cut_mem,he]
  · have ho : coeff star S e = 1 :=
      (by decide : ∀ u : ZMod 2, u ≠ 0 → u = 1) _ he
    simp [cut_mem,ho]

omit [Fintype I] [DecidableEq I] in
lemma chi_dep (T : Finset I) {z z' : I → Bool} (he : ∀ i ∈ T, z i = z' i) :
    chi T z = chi T z' := by
  unfold chi
  congr 1
  exact sum_congr rfl fun i hi => by rw [he i hi]

noncomputable def moment (T : Finset I) : ((I → Bool) → ℚ) →ₗ[ℚ] ℚ :=
  (dual star charge).comp (show ((I → Bool) → ℚ) →ₗ[ℚ] ((I → Bool) → ℚ) from {
    toFun := fun f => chi T * f
    map_add' := fun f g => mul_add _ f g
    map_smul' := fun a f => by
      funext z
      simp only [Pi.mul_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      ring })

lemma moment_apply (T : Finset I) (f : (I → Bool) → ℚ) :
    moment star charge T f = dual star charge (fun z => chi T z * f z) := rfl

lemma extend_moment {d : ℕ} (gap : ShoreGap star (3*d))
    {f : (I → Bool) → ℚ} {k : ℕ} (hk : k < d)
    (low : f ∈ Submodule.span ℚ (chi '' {A : Finset I | A.card ≤ k}))
    (van : ∀ T : Finset I, T.card ≤ d → moment star charge T f = 0)
    (T : Finset I) (ht : T.card ≤ d+1) : moment star charge T f = 0 := by
  by_cases h : ∃ A : Finset I, A.card ≤ k ∧ ∃ S ∈ small V, cut star S = T ∆ A
  · obtain ⟨A,ha,S,hs,he⟩ := h
    let c := sign (∑ v ∈ S, charge v)
    have hl : f ∈ LinearMap.ker (moment star charge T - c • moment star charge A) := by
      refine Submodule.span_le.mpr ?_ low
      rintro _ ⟨B,hb,rfl⟩
      change B.card ≤ k at hb
      let F := T ∪ A ∪ B
      have hF : F.card ≤ 3*d := by
        have h₁ := card_union_le T A
        have h₂ := card_union_le (T ∪ A) B
        unfold F
        omega
      have vis : S ∈ visible star F := by
        refine mem_filter.mpr ⟨hs,?_⟩
        rw [he]
        exact symmDiff_subset_union.trans subset_union_left
      have htog := dual_toggle star charge gap hF vis (fun z => chi T z * chi B z)
        (fun z z' hz => by dsimp only; rw [chi_dep T (fun i hi => hz i (mem_union_left _ (mem_union_left _ hi))),
          chi_dep B (fun i hi => hz i (mem_union_right _ hi))])
      have idn : (fun z => sign (parity star charge S z) * (chi T z * chi B z)) =
          c • (fun z => chi A z * chi B z) := by
        funext z
        have hsquare : chi T z * chi T z = 1 := by rw [← chi_delta]; simp
        rw [sign_parity_eq,he,chi_delta,Pi.smul_apply,smul_eq_mul]
        change c * _ * _ = c * _
        calc
          _ = c * (chi A z * chi B z) * (chi T z * chi T z) := by ring
          _ = _ := by rw [hsquare,mul_one]
      dsimp only at htog
      rw [idn,map_smul] at htog
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]
      exact htog.symm
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      van A (by omega),smul_zero,sub_zero] at hl
    exact hl
  · change f ∈ LinearMap.ker (moment star charge T)
    refine Submodule.span_le.mpr ?_ low
    rintro _ ⟨B,hb,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [moment_apply]
    simp_rw [← chi_delta]
    exact dual_chi_zero star charge _ fun hm => h ⟨B,hb,hm⟩

end PCL.TS
