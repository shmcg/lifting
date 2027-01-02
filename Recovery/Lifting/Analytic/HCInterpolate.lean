import Lifting.Analytic.HCComparison
import Lifting.Arbitrary.Recovery
import Mathlib.Analysis.MeanInequalities

/-! One-letter hypercontractivity tensorizes. Interpolating the corresponding
profile estimate and the original expansion controls all bounded factors. -/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive Filter Topology
open scoped Classical BigOperators
variable {γ p C : ℝ} {X Y : Type} [Fintype X] [Fintype Y]

variable {n : ℕ} {G : Gadget X Y} {q s r : ℝ}

lemma hc_tensor (H : HC G q) (hq : 0 < q)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (z : Balanced.Word n) :
    profile G (fun x y => u x * v y) z ≤ normp q u * normp q v := by
  induction n with
  | zero =>
    have h₀ {U : Type} [Fintype U] (f : (Fin 0 → U) → ℝ) (hf : ∀ x, 0 ≤ f x) :
        normp q f = f default := by
      apply (Real.rpow_left_inj (np_nn _ _) (hf _) hq.ne').mp
      rw [norm_rpow hf hq]
      simp
    rw [h₀ u hu,h₀ v hv]
    simp [profile]
  | succ n ih =>
    obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
    let U := fun (x : Fin n → X) a => u (Fin.cons a x)
    let V := fun (y : Fin n → Y) b => v (Fin.cons b y)
    have eq {A T : Type} [Fintype A] [Fintype T] (F : A → T → ℝ) :
        whole q F = normp q (fun x => normp q (F x)) := by
      unfold whole
      rw [normp]
      simp_rw [abs_of_nonneg (np_nn _ _)]
      congr 1
      refine expect_congr rfl fun x _ => ?_
      unfold normp
      rw [← Real.rpow_mul (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hq.ne',Real.rpow_one]
    change profile G _ (Fin.cons b t) ≤ _
    rw [Signed.profile_cons,cons_norm,cons_norm,eq,eq]
    refine le_trans ?_ (ih (fun x => normp q (U x)) (fun y => normp q (V y))
      (fun _ => np_nn _ _) (fun _ => np_nn _ _) t)
    refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
    exact mul_le_mul_of_nonneg_right (H b (U x) (V y) (fun _ => hu _) (fun _ => hv _))
      (prod_nonneg fun i _ => G.dens_nonneg _ _ _)

lemma split_interp {B : ℝ} {f : Balanced.Word n → ℝ} (E : Expansion γ C f)
    (hg : 0 ≤ γ) (hs : 0 < s) (hs' : s < 1) (hf : ∀ z, f z ≤ B) :
    Nonempty (Expansion (γ^(1-s)) (B^s*C^(1-s)) f) := by
  let := E.fin
  refine ⟨⟨E.I,E.fin,E.s,E.c,E.nn,E.eq,?_⟩⟩
  intro z
  let a (i : E.I) := E.c i * cube (E.s i) z
  let b (i : E.I) := γ ^ width (E.s i) * a i
  have ha (i) : 0 ≤ a i := mul_nonneg (E.nn _) (prod_nonneg fun _ _ => lit_nn _ _)
  have hb (i) : 0 ≤ b i := mul_nonneg (pow_nonneg hg _) (ha i)
  have hw : 0 < 1-s := sub_pos.mpr hs'
  have hr : HolderConjugate s⁻¹ (1-s)⁻¹ := holderConjugate_iff.mpr
    ⟨one_lt_inv₀ hs |>.mpr hs',by simp⟩
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg univ (f := fun i => a i ^ s)
    (g := fun i => b i ^ (1-s)) hr
    (fun i _ => Real.rpow_nonneg (ha i) _) (fun i _ => Real.rpow_nonneg (hb i) _)
  simp only [← Real.rpow_mul (ha _),← Real.rpow_mul (hb _),mul_inv_cancel₀ hs.ne',
    mul_inv_cancel₀ hw.ne',Real.rpow_one,one_div,inv_inv] at hh
  refine le_trans ?_ (hh.trans (mul_le_mul
    (Real.rpow_le_rpow (sum_nonneg fun i _ => ha i) (show ∑ i, a i ≤ B by
      simpa only [E.eq,a] using hf z) hs.le)
    (Real.rpow_le_rpow (sum_nonneg fun i _ => hb i) (E.price z) hw.le)
    (Real.rpow_nonneg (sum_nonneg fun i _ => hb i) _)
    (Real.rpow_nonneg ((sum_nonneg fun i _ => ha i).trans (by simpa only [E.eq,a] using hf z)) _)))
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  change (γ ^ (1-s)) ^ width (E.s i) * a i = a i ^ s * b i ^ (1-s)
  unfold b
  rw [Real.mul_rpow (pow_nonneg hg _) (ha i),mul_left_comm (a i ^ s),
    ← Real.rpow_add_of_nonneg (ha i) hs.le hw.le,add_sub_cancel,Real.rpow_one,
    ← Real.rpow_mul_natCast hg,← Real.rpow_natCast_mul hg,mul_comm (1-s)]

lemma bound_norm [Nonempty X] {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) {B : ℝ} (hB : 0 ≤ B)
    (hp : 0 < p) (hb : ∀ x, u x ≤ B) :
    normp p u ≤ B := by
  rw [← Real.rpow_le_rpow_iff (np_nn _ _) hB hp,norm_rpow hu hp]
  exact expect_le univ_nonempty fun x _ => Real.rpow_le_rpow (hu _) (hb _) hp.le

variable [Nonempty X] [Nonempty Y]

lemma bounded_expansion (H : HC G q) (hq : 0 < q) (hg : 1 < γ)
    (hr : 1 < r) (H₀ : PositiveRecovery G γ r)
    (hs : 0 < s) (hs' : s < 1)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, u x ≤ A) (hb : ∀ y, v y ≤ B) :
    Nonempty (Expansion (γ^(1-s)) ((normp q u ^ s * A^(1-s)) * (normp q v ^ s * B^(1-s)))
      (profile G (fun x y => u x * v y))) := by
  obtain ⟨E⟩ := H₀ n (fun x y => u x * v y) (fun _ : Unit => u) (fun _ => v)
    (fun _ => hu) (fun _ => hv) (fun x y => by simp)
  simp only [Fintype.sum_unique] at E
  obtain ⟨D⟩ := split_interp E (zero_lt_one.trans hg).le hs hs' (hc_tensor H hq u v hu hv)
  refine ⟨⟨D.I,D.fin,D.s,D.c,D.nn,D.eq,?_⟩⟩
  intro z
  refine le_trans (D.price z) ?_
  rw [mul_mul_mul_comm (normp q u ^ s),← Real.mul_rpow hA hB,← Real.mul_rpow (np_nn _ _) (np_nn _ _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (np_nn _ _) (np_nn _ _))
    (mul_le_mul (bound_norm hu hA (zero_lt_one.trans hr) ha)
      (bound_norm hv hB (zero_lt_one.trans hr) hb) (np_nn _ _) hA) (sub_nonneg.mpr hs'.le))
    (Real.rpow_nonneg (mul_nonneg (np_nn _ _) (np_nn _ _)) _)

end BaseLimit
