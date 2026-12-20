import PCProof.Basic

/-!
# The local algebraic step

We keep the pinned coordinates in the product kernel. At any child we can
factor out all *its* pinned literals before expanding in the other variables.
This proves the subcube refinement property directly in every characteristic.
-/

namespace PCL

open Finset

variable {I U J Z K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K]

namespace Local

/-- The scalar factor at an addressed Boolean bit.  It vanishes on
mismatches and has the sign of the addressed value on matches. -/
def fac (a z : Bool) : K :=
  (if a then (1 : K) else 0) + ((if z then (1 : K) else 0) - 1)

/-- A cylinder with a constant sign. -/
def cyl (S : Finset I) (v : I → Bool) : (I → Bool) → K :=
  fun z => ∏ i ∈ S, (fac (v i) (z i) : K)

/-- The contribution of any mask H. -/
def proj (sel : U → I → Bool) (b : (U → K) →ₗ[K] K) (H : U → K) :
    (I → Bool) → K :=
  fun z => b (fun u => H u * ∏ i, (fac (sel u i) (z i) : K))

/-- On variables not pinned by S, force exactly the coordinates outside t
to be false. -/
def extend (S : Finset I) (v : I → Bool) : I → Bool :=
  fun i => if i ∈ S then v i else false

lemma prod_extend (S t : Finset I) (v z : I → Bool) (ht : t ⊆ Sᶜ) :
    cyl tᶜ (extend S v) z =
      (∏ i ∈ S, (fac (v i) (z i) : K)) *
      ∏ i ∈ Sᶜ \ t, ((if z i then (1 : K) else 0) - 1) := by
  have hdis : Disjoint S (Sᶜ \ t) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hi').1) hi
  have heq : tᶜ = S ∪ (Sᶜ \ t) := by
    ext i
    by_cases h : i ∈ S
    · have hn : i ∉ t := fun hit => (Finset.mem_compl.mp (ht hit)) h
      simp [hn, h]
    · simp [h]
  unfold cyl
  rw [heq, Finset.prod_union hdis]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp [extend, hi]
  · apply Finset.prod_congr rfl
    intro i hi
    have hn := Finset.mem_compl.mp (Finset.mem_sdiff.mp hi).1
    simp [extend, hn, fac]

lemma expansion (sel : U → I → Bool) (b : (U → K) →ₗ[K] K) (H : U → K)
    (S : Finset I) (v : I → Bool)
    (hfix : ∀ u, H u ≠ 0 → ∀ i ∈ S, sel u i = v i) :
    proj sel b H =
      ∑ t ∈ Sᶜ.powerset,
        b (fun u => H u * ∏ i ∈ t, (if sel u i then (1 : K) else 0)) •
          cyl tᶜ (extend S v) := by
  funext z
  have heq :
      (fun u => H u * ∏ i, (fac (sel u i) (z i) : K)) =
        ∑ t ∈ Sᶜ.powerset, (cyl tᶜ (extend S v) z : K) •
          (fun u => H u * ∏ i ∈ t, (if sel u i then (1 : K) else 0)) := by
    funext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hz : H u = 0
    · simp [hz]
    rw [← Finset.prod_mul_prod_compl S]
    have hp : (∏ i ∈ S, (fac (sel u i) (z i) : K)) =
        ∏ i ∈ S, (fac (v i) (z i) : K) := by
      exact Finset.prod_congr rfl (fun i hi => by rw [hfix u hz i hi])
    have hexp : (∏ i ∈ Sᶜ, (fac (sel u i) (z i) : K)) =
        ∑ t ∈ Sᶜ.powerset,
          (∏ i ∈ t, (if sel u i then (1 : K) else 0)) *
            ∏ i ∈ Sᶜ \ t, ((if z i then (1 : K) else 0) - 1) := by
      unfold fac
      exact Finset.prod_add _ _ _
    rw [hp, hexp, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [prod_extend S t v z (Finset.mem_powerset.mp ht)]
    ac_rfl
  unfold proj
  rw [heq, map_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro t _
  exact mul_comm _ _

lemma recover (sel : U → I → Bool) (b : (U → K) →ₗ[K] K)
    (S : Finset I) (v : I → Bool)
    (hfix : ∀ u, ∀ i ∈ S, sel u i = v i)
    (high : ∀ t ⊆ Sᶜ, b (fun u => ∏ i ∈ t, (if sel u i then (1 : K) else 0)) =
      if t = Sᶜ then 1 else 0) :
    proj sel b (fun _ => 1) = cyl S v := by
  rw [expansion sel b (fun _ => 1) S v (fun u _ => hfix u)]
  simp only [one_mul]
  rw [Finset.sum_eq_single_of_mem Sᶜ (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · rw [high _ (Finset.Subset.refl _), if_pos rfl, one_smul, compl_compl]
    funext z
    apply Finset.prod_congr rfl
    intro i hi
    simp [extend, hi]
  · intro t ht hne
    rw [high t (Finset.mem_powerset.mp ht), if_neg hne, zero_smul]

omit [DecidableEq I] in
lemma sum_proj (sel : U → I → Bool) (b : (U → K) →ₗ[K] K)
    (H : J → U → K) (h : ∀ u, ∑ j, H j u = 1) :
    ∑ j, proj sel b (H j) = proj sel b (fun _ => 1) := by
  funext z
  simp only [Finset.sum_apply, proj, ← map_sum]
  congr 1
  funext u
  simp only [Finset.sum_apply, ← Finset.sum_mul, h]


lemma proj_mem (sel : U → I → Bool) (b : (U → K) →ₗ[K] K)
    (H : U → K) (S : Finset I) (v : I → Bool)
    (hfix : ∀ u, H u ≠ 0 → ∀ i ∈ S, sel u i = v i)
    {D : ℕ}
    (hkill : ∀ t : Finset I, t.card < Fintype.card I - D →
      b (fun u => H u * ∏ i ∈ t, (if sel u i then (1 : K) else 0)) = 0)
    (W : Submodule K ((I → Bool) → K))
    (hsub : ∀ (T : Finset I) (w : I → Bool), T.card ≤ D → S ⊆ T →
      (∀ i ∈ S, w i = v i) → cyl T w ∈ W) : proj sel b H ∈ W := by
  rw [expansion sel b H S v hfix]
  apply W.sum_mem
  intro t ht
  by_cases h : t.card < Fintype.card I - D
  · rw [hkill t h, zero_smul]
    exact W.zero_mem
  apply W.smul_mem
  apply hsub
  · rw [Finset.card_compl]
    omega
  · intro i hi
    exact Finset.mem_compl.mpr (fun hit =>
      Finset.mem_compl.mp (Finset.mem_powerset.mp ht hit) hi)
  · intro i hi
    simp [extend, hi]

omit [Fintype I] [DecidableEq I] in
lemma phase_ne_zero (S : Finset I) (v : I → Bool) : (cyl S v v : K) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  cases h : v i <;> simp [fac]


lemma cyl_apply (S : Finset I) (v z : I → Bool) :
    (cyl S v z : K) =
      (cyl S v v : K) * (if (∀ i ∈ S, z i = v i) then 1 else 0) := by
  by_cases h : ∀ i ∈ S, z i = v i
  · rw [if_pos h, mul_one]
    apply Finset.prod_congr rfl
    intro i hi
    rw [h i hi]
  · rw [if_neg h, mul_zero]
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨hs, hne⟩ := Classical.not_imp.mp hi
    apply Finset.prod_eq_zero hs
    cases h₁ : v i <;> cases h₂ : z i <;> simp_all [fac]

end Local

lemma Local.cyl_eq_smul (S : Finset I) (v : I → Bool) :
    (Local.cyl S v : (I → Bool) → K) =
       (Local.cyl S v v : K) • cube K S v := by
  funext z
  rw [Local.cyl_apply S v z]
  simp only [Pi.smul_apply, smul_eq_mul, cube]
  by_cases h : ∀ i ∈ S, z i = v i <;> simp [h]

/-- Turn one local cover into a bounded-degree PC derivation.
The moment conditions are on the physical representatives U. -/
theorem local_step {R : (I → Bool) → Z → Prop} {D : ℕ}
    (sel : U → I → Bool) (H : J → U → K) (b : (U → K) →ₗ[K] K)
    (S : Finset I) (v : I → Bool) (T : J → Finset I) (w : J → I → Bool)
    (hfix : ∀ u, ∀ i ∈ S, sel u i = v i)
    (sumH : ∀ u, ∑ j, H j u = 1)
    (agree : ∀ j u, H j u ≠ 0 → ∀ i ∈ T j, sel u i = w j i)
    (kill : ∀ j (t : Finset I), t.card < Fintype.card I - D →
      b (fun u => H j u * ∏ i ∈ t, (if sel u i then (1 : K) else 0)) = 0)
    (high : ∀ t ⊆ Sᶜ, b (fun u => ∏ i ∈ t, (if sel u i then (1 : K) else 0)) =
      if t = Sᶜ then 1 else 0)
    (hs : S.card ≤ D)
    (hknown : ∀ j, PC K R D (T j) (w j)) : PC K R D S v := by
  have hid := (Local.sum_proj sel b H sumH).trans (Local.recover sel b S v hfix high)
  rw [Local.cyl_eq_smul S v] at hid
  classical
  let L : Set (Finset I × (I → Bool)) := {p | p.1.card ≤ D ∧
    ∃ j, T j ⊆ p.1 ∧ ∀ i ∈ T j, p.2 i = w j i}
  let base : (Finset I × (I → Bool)) → Finset I × (I → Bool) :=
    fun p => if h : p ∈ L then (T h.2.choose, w h.2.choose) else p
  have base_eq (p) (h : p ∈ L) : base p = (T h.2.choose, w h.2.choose) :=
    dif_pos h
  apply PC.step hs L base (fun _ h => h.1)
  · intro p h
    rw [base_eq p h]
    exact h.2.choose_spec.1
  · intro p h
    rw [base_eq p h]
    exact h.2.choose_spec.2
  · intro p h
    rw [base_eq p h]
    exact hknown _
  · let W := Submodule.span K ((fun p : Finset I × (I → Bool) => cube K p.1 p.2) '' L)
    have hsum : ∑ j, Local.proj sel b (H j) ∈ W := by
      apply W.sum_mem
      intro j _
      apply Local.proj_mem sel b (H j) (T j) (w j) (agree j) (kill j) W
      intro A a hA hsub heq
      rw [Local.cyl_eq_smul A a]
      apply W.smul_mem
      exact Submodule.subset_span ⟨(A,a), ⟨hA, j, hsub, heq⟩, rfl⟩
    rw [hid] at hsum
    have hc := W.smul_mem (Local.cyl S v v : K)⁻¹ hsum
    rwa [inv_smul_smul₀ (Local.phase_ne_zero _ _)] at hc

end PCL
