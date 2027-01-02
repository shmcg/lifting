import Lifting.Analytic.HCLayers

/-! Interpolation gives prefactor one on rectangles; finite dyadic
decomposition gives a dimension-independent prefactor for nonnegative products. -/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive Filter Topology
open scoped Classical BigOperators
variable {γ p C : ℝ} {X Y : Type} [Fintype X] [Fintype Y]

variable {q s r : ℝ} {G : Gadget X Y}

lemma factor_cost {u : X → ℝ} (hu : ∀ x, u x = 0 ∨ u x = 1)
    (hq : 0 < q) (hp : 0 < p) (h : q < p*s) :
    normp q u ^ s ≤ normp p u := by
  have ht {a : ℝ} (ha : 0 < a) (x : X) : |u x| ^ a = u x := by
    rcases hu x with h|h <;> simp [h,ha.ne']
  have hm : 0 ≤ 𝔼 x, u x := expect_nonneg fun x _ => by rcases hu x with h|h <;> simp [h]
  have hm' : (𝔼 x, u x) ≤ 1 := by
    by_cases hr : Nonempty X
    · exact expect_le univ_nonempty fun x _ => by rcases hu x with h|h <;> simp [h]
    · let : IsEmpty X := not_nonempty_iff.mp hr
      simp
  simp only [normp,ht hq,ht hp]
  rw [← Real.rpow_mul hm]
  have hh : 1/p < 1/q*s := by field_simp; linarith
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp hm hm' hh.le
    (fun _ h0 => False.elim (ne_of_gt ((one_div_pos.mpr hp).trans hh) h0))

variable [Nonempty X] [Nonempty Y]
lemma cost_indicators (H : HC G q) (hq : 0 < q) (hp : 0 < p) (hg : 1 < γ)
    (hr : 1 < r) (H₀ : PositiveRecovery G γ r)
    (hs : 0 < s) (hs' : s < 1) (h : q < p*s) :
    Indicators G (γ^(1-s)) p 1 := by
  intro n u v hu hv
  have bt {Z : Type} (f : Z → ℝ) (hf : ∀ z, f z = 0 ∨ f z = 1) (z) :
      0 ≤ f z ∧ f z ≤ 1 := by rcases hf z with e|e <;> simp [e]
  obtain ⟨D⟩ := bounded_expansion H hq hg hr H₀ hs hs' u v
    (fun x => (bt u hu x).1) (fun y => (bt v hv y).1) zero_le_one zero_le_one
    (fun x => (bt u hu x).2) (fun y => (bt v hv y).2)
  refine ⟨⟨D.I,D.fin,D.s,D.c,D.nn,D.eq,?_⟩⟩
  intro z
  refine (D.price z).trans ?_
  rw [Real.one_rpow,mul_one,mul_one,one_mul]
  exact mul_le_mul (factor_cost hu hq hp h) (factor_cost hv hq hp h)
    (Real.rpow_nonneg (np_nn _ _) _) (np_nn _ _)

lemma cost_factors (H : HC G q) (hq : 0 < q) (hp : q < p) (hg : 1 < γ)
    (hr : 1 < r) (H₀ : PositiveRecovery G γ r)
    (hs : 0 < s) (hs' : s < 1) (h : q < p*s) :
    Factors G (γ^(1-s)) p (layerCost p q s ^ 2) := by
  intro n u v hu hv
  obtain ⟨m,U,A,hU,hA,ha,he,hc⟩ := layers hu hq hp hs hs' h
  obtain ⟨l,V,B,hV,hB,hb,hf,hd⟩ := layers hv hq hp hs hs' h
  let f := fun ij : Fin m × Fin l => profile G (fun x y => U ij.1 x * V ij.2 y)
  let a := fun i => normp q (U i)^s * A i^(1-s)
  let b := fun j => normp q (V j)^s * B j^(1-s)
  obtain ⟨D⟩ := combine (γ := γ^(1-s)) (fun ij : Fin m × Fin l => a ij.1 * b ij.2) f
    (fun ij => bounded_expansion H hq hg hr H₀ hs hs' (U ij.1) (V ij.2) (hU _) (hV _)
      (hA _) (hB _) (ha _) (hb _))
  have e : profile G (fun x y => u x * v y) = fun z => ∑ ij, f ij z := by
    funext z
    simp only [f,profile,he,hf,mul_sum,Fintype.sum_prod_type,sum_mul,expect_sum_comm]
    rw [sum_comm]
  rw [e]
  refine ⟨⟨D.I,D.fin,D.s,D.c,D.nn,D.eq,?_⟩⟩
  intro z
  refine (D.price z).trans ?_
  rw [Fintype.sum_prod_type,← sum_mul_sum,sq,mul_mul_mul_comm]
  exact mul_le_mul hc hd (sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (np_nn _ _) _)
    (Real.rpow_nonneg (hB i) _)) (mul_nonneg (layerCost_pos hq h).le (np_nn _ _))

theorem sufficient (HG : Combinatorial G) (H : HC G q) (hq : 1 ≤ q) (hp : q < p) :
    ∃ γ C : ℝ, 1 < γ ∧ 0 < C ∧ Indicators G γ p 1 ∧ Factors G γ p C := by
  obtain ⟨r,γ,hr,_,hg,H₀⟩ := (positive_iff G).mpr HG
  have hq' := zero_lt_one.trans_le hq
  have hp' := hq'.trans hp
  obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_one hp').mpr hp)
  have hs0 := (div_pos hq' hp').trans hs
  have h : q < p*s := by rw [mul_comm]; exact (div_lt_iff₀ hp').mp hs
  exact ⟨_,_,Real.one_lt_rpow hg (sub_pos.mpr hs'),sq_pos_of_pos (layerCost_pos hq' h),
    cost_indicators H hq' hp' hg hr H₀ hs0 hs' h,cost_factors H hq' hp hg hr H₀ hs0 hs' h⟩

end BaseLimit
