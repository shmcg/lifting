module

public import Lifting.Balanced.SOSReconstruct
public import Lifting.Balanced.Smooth.LastCut
public import Lifting.Balanced.SOSTransport

@[expose] public section

/-!
# A dimension-free last cut

Shrink the regularized penultimate frame before the last linear cut. The
discarded part of the change costs at most η I. This gives the correct
trace bound without needing a further correction interval.
-/

noncomputable section
namespace Balanced.Swap
set_option linter.concreteInstances false
variable [sys : SmoothLift.System]
open Finset Matrix SmoothLift.Switch SmoothLift.FinalDegree
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {r J : Type} [Fintype r] [Fintype J]
    {a b L η δ : ℝ}

lemma Ktrace (ha : 0 < a) (A : (Fin n → X) → Mat r)
    (ht : ∀ x, (A x).trace ≤ 1) (x : W n) :
    (Kmat 0 a (input A) x).trace ≤ 1 := by
  rw [Kmat, trace_sum]
  refine le_trans (sum_le_sum ?_) (Kmat_prob 0 a x).le
  intro y _
  rw [trace_smul, smul_eq_mul]
  exact mul_le_of_le_one_right (Kmat_nonneg (by norm_num) ha.le ha x y) (ht _)

variable [DecidableEq r]
-- Keep the two Gram bounds until the trace and operator estimates diverge.
set_option maxHeartbeats 800000 in
private theorem shrink_gram (ha : 0 < a) (hab : a < b) (hη : 0 < η) (hδ : 0 ≤ δ)
    (A : (Fin n → X) → Mat r) (hp : ∀ x, (A x).PosSemidef) (ht : ∀ x, A x ≤ 1)
    (V : W n → Matrix J r ℝ)
    (hev : gram V = Kmat 0 a (input A) + η • (1 : W n → Mat r))
    (he : (Kmat 0 b (input A) + η • (1 : W n → Mat r)) - gram (cut a b L V) ≤
        δ • (Kmat 0 b (input A) + η • (1 : W n → Mat r))) :
    ∃ T : W n → Matrix J r ℝ, gram T ≤ Kmat 0 a (input A) ∧
      gram (cut a b L T) ≤ Kmat 0 b (input A) ∧
      Kmat 0 b (input A) - gram (cut a b L T) ≤ (3*η + 2*δ*(1+η)) • (1 : W n → Mat r) := by
  let S := Kmat 0 a (input A)
  let U := Kmat 0 b (input A)
  have hb := ha.trans hab
  have hs : 0 ≤ S := by
    have h := Kmat_mono (le_refl (0:ℝ)) ha.le ha (G := fun _ => (0 : Mat r))
      (H := input A) (fun _ => (hp _).nonneg)
    rw [Kmat_constant] at h
    exact h
  choose T htT herr hchange using
    fun x => remove_floor hη (hs x) (V x) (congrFun hev x)
  have hgram : gram T ≤ S := htT
  have hgram' : S - gram T ≤ η • (1 : W n → Mat r) := herr
  have hdiff : gram (T-V) ≤ η • (1 : W n → Mat r) := hchange
  have hconst : Kmat a b (1 : W n → Mat r) = 1 := Kmat_constant a b 1
  have hsup : U ≤ (1 : W n → Mat r) := SmoothLift.End.target_bound b hb A ht
  have htower : Kmat a b S = U := tower_Kmat 0 a b ha (input A)
  have ht0 : gram (cut a b L T) ≤ Kmat a b (gram T) := fun x =>
    sub_nonneg.mp (tail_nonneg ha.le hab.le hb L T x)
  have ht1 : gram (cut a b L T) ≤ U :=
    ht0.trans ((Kmat_mono ha.le hab.le hb hgram).trans_eq htower)
  have htv : tail a b L V ≤ (δ * (1+η)) • (1 : W n → Mat r) := by
    have h : Kmat a b (gram V) = U + η • (1 : W n → Mat r) := by
      rw [hev, Kmat_add, Kmat_smul, hconst]
      exact congrArg (· + η • (1 : W n → Mat r)) htower
    have hu : U + η • (1 : W n → Mat r) ≤ (1+η) • (1 : W n → Mat r) := by
      rw [add_smul, one_smul]
      exact add_le_add hsup le_rfl
    intro x
    rw [tail,h, ← smul_smul]
    exact (he x).trans (SmoothLift.Projection.mono_smul_psd (hu x) hδ)
  have htd : tail a b L (T-V) ≤ η • (1 : W n → Mat r) := by
    have h := Kmat_mono ha.le hab.le hb hdiff
    rw [Kmat_smul, hconst] at h
    intro x
    exact le_trans (sub_le_self _ (posSemidef_conjTranspose_mul_self _).nonneg) (h x)
  have hind := Kmat_mono ha.le hab.le hb hgram'
  rw [Kmat_sub, htower, Kmat_smul, hconst] at hind
  have ht2 := (tail_add ha.le hab.le hb (T-V) V (L:=L)).trans
    (add_le_add (add_le_add htd htd) (add_le_add htv htv))
  rw [sub_add_cancel] at ht2
  have ht3 : U - gram (cut a b L T) ≤ (3*η + 2*δ*(1+η)) • (1 : W n → Mat r) := by
    have h := add_le_add hind ht2
    apply le_trans _ (le_trans h ?_)
    · apply le_of_eq
      change U - gram (cut a b L T) = U - Kmat a b (gram T) + (Kmat a b (gram T) - gram (cut a b L T))
      abel
    · exact le_of_eq (by module)
  exact ⟨T,hgram,ht1,ht3⟩

/-- Operator bounds for the quantum simulation, with no trace assumption. -/
theorem shrink_op (ha : 0 < a) (hab : a < b) (hη : 0 < η) (hδ : 0 ≤ δ)
    (A : (Fin n → X) → Mat r) (hp : ∀ x, (A x).PosSemidef) (ht : ∀ x, A x ≤ 1)
    (V : W n → Matrix J r ℝ)
    (hev : gram V = Kmat 0 a (input A) + η • (1 : W n → Mat r))
    (he : (Kmat 0 b (input A) + η • (1 : W n → Mat r)) - gram (cut a b L V) ≤
        δ • (Kmat 0 b (input A) + η • (1 : W n → Mat r))) :
    ∃ T : W n → Matrix J r ℝ, gram T ≤ 1 ∧
      gram (cut a b L T) ≤ Kmat 0 b (input A) ∧
      Kmat 0 b (input A) - gram (cut a b L T) ≤ (3*η + 2*δ*(1+η)) • (1 : W n → Mat r) := by
  obtain ⟨T,hT,hC,he'⟩ := shrink_gram ha hab hη hδ A hp ht V hev he
  exact ⟨T,hT.trans (SmoothLift.End.target_bound a ha A ht),hC,he'⟩

/-- The PSD residual allows the quantum frame to be completed exactly. -/
theorem last_shrink_psd (ha : 0 < a) (hab : a < b) (hη : 0 < η) (hδ : 0 ≤ δ)
    (A : (Fin n → X) → Mat r) (hp : ∀ x, (A x).PosSemidef) (ht : ∀ x, (A x).trace ≤ 1)
    (V : W n → Matrix J r ℝ)
    (hev : gram V = Kmat 0 a (input A) + η • (1 : W n → Mat r))
    (he : (Kmat 0 b (input A) + η • (1 : W n → Mat r)) - gram (cut a b L V) ≤
        δ • (Kmat 0 b (input A) + η • (1 : W n → Mat r))) :
    ∃ T : W n → Matrix J r ℝ, (∀ x, frobSq (T x) ≤ 1) ∧
      (∀ x, frobSq (cut a b L T x) ≤ 1) ∧ gram (cut a b L T) ≤ Kmat 0 b (input A) ∧
      (∀ x, frobSq (Kmat 0 b (input A) x - gram (cut a b L T) x)
        ≤ 3*η + 2*δ*(1+η)) := by
  have hb := ha.trans hab
  obtain ⟨T,hgram,ht1,ht3⟩ := shrink_gram ha hab hη hδ A hp
    (fun x => psd_le_one (hp x).nonneg (ht x)) V hev he
  refine ⟨T, fun x => ?_, fun x => ?_, ht1, fun x => ?_⟩
  · rw [← trace_gram]
    exact (trace_mono (hgram x)).trans (Ktrace ha A ht x)
  · rw [← trace_gram]
    exact (trace_mono (ht1 x)).trans (Ktrace hb A ht x)
  · refine small_frob (by positivity) (sub_nonneg.mpr (ht1 x)) (ht3 x) ?_
    exact (trace_mono (sub_le_self _ (posSemidef_conjTranspose_mul_self _).nonneg)).trans
      (Ktrace hb A ht x)

theorem last_shrink (ha : 0 < a) (hab : a < b) (hη : 0 < η) (hδ : 0 ≤ δ)
    (A : (Fin n → X) → Mat r) (hp : ∀ x, (A x).PosSemidef) (ht : ∀ x, (A x).trace ≤ 1)
    (V : W n → Matrix J r ℝ)
    (hev : gram V = Kmat 0 a (input A) + η • (1 : W n → Mat r))
    (he : (Kmat 0 b (input A) + η • (1 : W n → Mat r)) - gram (cut a b L V) ≤
        δ • (Kmat 0 b (input A) + η • (1 : W n → Mat r))) :
    ∃ T : W n → Matrix J r ℝ, (∀ x, frobSq (T x) ≤ 1) ∧
      (∀ x, frobSq (cut a b L T x) ≤ 1) ∧
      (∀ x, frobSq (Kmat 0 b (input A) x - gram (cut a b L T) x)
        ≤ 3*η + 2*δ*(1+η)) := by
  obtain ⟨T,hT,hC,_,he'⟩ := last_shrink_psd ha hab hη hδ A hp ht V hev he
  exact ⟨T,hT,hC,he'⟩

/-- Common interface to finite-product fourth-mean interpolation. -/
def Fourth (ν C c : ℝ) : Prop :=
  ∀ {Ω I : Type} [Fintype Ω] [Fintype I] {n : ℕ} (law : Ω → ℝ),
    (∀ x, 0 ≤ law x) → (∑ x, law x) = 1 →
    ∀ (F : (Fin n → Ω) → I → ℝ) (B : ℝ), 1 ≤ B →
    (∀ w, ∑ i, (F w i)^2 ≤ 1) →
    (∀ k : ℕ, ∃ P : (Fin n → Ω) → I → ℝ, (∀ i, DegreeLT k (fun w => P w i)) ∧
      (∑ w, (∏ j, law (w j)) * ∑ i, (F w i - P w i)^2) ≤ B * Real.exp (-ν*k)) →
    ∀ d : ℕ, ∃ H : (Fin n → Ω) → I → ℝ, (∀ i, DegreeLT d (fun w => H w i)) ∧
      (∑ w, (∏ j, law (w j)) * (∑ i, (F w i - H w i)^2)^2) ≤
        C * B * Real.exp (-c*d)

omit sys in
lemma degree_convert {i α : Type} {d : ℕ} {f : (i → α) → ℝ}
    (hf : SmoothLift.DegreeLT d f) : DegreeLT d f := hf

open SmoothLift.Reconstruct

omit [DecidableEq r] in
lemma fourth_cut (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hL : 0 ≤ L)
    {C c : ℝ} (hfour : Fourth (rate a b) C c)
    (T : W n → Matrix J r ℝ) (hT : ∀ x, frobSq (T x) ≤ 1)
    (hF : ∀ x, frobSq (cut a b L T x) ≤ 1) (d : ℕ) :
    ∃ H : W n → Matrix (R n × J) r ℝ,
      (∀ i j, DegreeLT d (fun w => H w i j)) ∧
      (∑ w, μ b w * frobSq (cut a b L T w - H w)^2)
        ≤ C * Real.exp L * Real.exp (-c*d) := by
  let F := fun (w : W n) (p : (R n × J) × r) => cut a b L T w p.1 p.2
  have hu (w) : ∑ i, (F w i)^2 ≤ 1 := by
    simpa only [Fintype.sum_prod_type, F,frobSq] using hF w
  have hmass : (∑ x, μ a x * frobSq (T x)) ≤ 1 := by
    refine le_trans (sum_le_sum fun x _ => mul_le_of_le_one_right ?_ (hT x)) (muSum a).le
    exact SmoothLift.Tensor.mass_nonneg (fun _ => law_nn ha.le (hab.le.trans hb)) x
  have hb0 := ha.trans hab
  have hh := hfour (law b) (law_nn hb0.le hb) (law_one b) F (Real.exp L)
    (Real.one_le_exp hL) hu


  have hk (k : ℕ) : ∃ P : W n → ((R n × J) × r) → ℝ,
      (∀ i, DegreeLT k (fun w => P w i)) ∧
      (∑ w, (∏ j, law b (w j)) * ∑ i, (F w i - P w i)^2)
        ≤ Real.exp L * Real.exp (-(rate a b)*k) := by
    refine ⟨fun w i => lower a b L k T w i.1 i.2, fun i => ?_, ?_⟩
    · exact low_degree k (fun x => T x i.1.2 i.2) i.1.1
    · have hh' := (matrix_bound ha hab hb L k T).trans
        (mul_le_of_le_one_right (Real.exp_pos _).le hmass)
      rw [← Real.exp_add, neg_mul, ← sub_eq_add_neg]
      simpa only [Fintype.sum_prod_type, F, μ, SmoothLift.Tensor.mass,
        SmoothLift.Projection.frobSq, Matrix.sub_apply] using hh'
  obtain ⟨H,hH,hE⟩ := hh hk d
  refine ⟨fun w => Matrix.of fun i j => H w (i,j), fun i j => hH (i,j), ?_⟩
  simpa only [Fintype.sum_prod_type, F, μ, SmoothLift.Tensor.mass, frobSq,
    Matrix.sub_apply, Matrix.of_apply] using hE

theorem cut_error (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hL : 0 ≤ L)
    (hη : 0 < η) (hδ : 0 ≤ δ) (hlast : SmoothLift.End.LastCut n r a b L η δ)
    {C c : ℝ} (hfour : Fourth (rate a b) C c)
    (A : (Fin n → X) → Mat r) (hp : ∀ x, (A x).PosSemidef)
    (ht : ∀ x, (A x).trace ≤ 1) (d : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (H : W n → Matrix J r ℝ),
      (∀ i j, DegreeLT d (fun w => H w i j)) ∧
      (∑ w, μ b w * frobSq (Kmat 0 b (input A) w - (H w)ᴴ * H w))
        ≤ stageError η δ (C * Real.exp L * Real.exp (-c*d)) := by
  obtain ⟨J,_,V,hV,_,he⟩ := hlast A hp (fun x => psd_le_one (hp x).nonneg (ht x))
  obtain ⟨T,htT,hF,hE⟩ := last_shrink ha hab hη hδ A hp ht V hV he
  obtain ⟨H,hH,h⟩ := fourth_cut ha hab hb hL hfour T htT hF d
  refine ⟨R n × J,inferInstance,H,hH,?_⟩
  exact avg_perturb (μ b) (SmoothLift.Tensor.mass_nonneg (fun _ => law_nn (ha.trans hab).le hb))
    (muSum b) _ _ H hF hE h

end Balanced.Swap
