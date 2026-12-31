import Lifting.Balanced.PositiveClip

/-! Fourier truncation becomes a conical junta after a small constant shift.
The remaining budget on the two branches pays for their common last level. -/
noncomputable section
namespace Balanced.Positive
open Finset
open scoped BigOperators

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ} {γ r p l : ℝ}

lemma billed {I : Type} [Fintype I] (hr : 1 < r) (hγ : r < γ) (d : ℕ)
    (w : I → ℝ) (a : I → Option Bool) (C : I → ℝ) (B : ℝ)
    (h : ∀ b, ∑ i, (γ^width1 (a i) * (w i * lit (a i) b)) * C i ≤ B) (b : Bool) :
    ∑ i, w i * bill γ r d (a i) (C i) b ≤ eta γ r (d+1) * B := by
  have hg : 0 < γ := by linarith
  have hq : 0 ≤ r/γ := div_nonneg (by linarith) hg.le
  have hq' : 0 ≤ (1-r/γ)/2 := by
    have := (div_lt_one hg).mpr hγ
    linarith
  let S (t : Bool) := ∑ i, (γ^width1 (a i) * (w i * lit (a i) t)) * C i
  have hbound : r/γ*S b + ((1-r/γ)/2)*S false + ((1-r/γ)/2)*S true ≤ B := by
    unfold S
    linarith only [mul_le_mul_of_nonneg_left (h b) hq,
      mul_le_mul_of_nonneg_left (h false) hq', mul_le_mul_of_nonneg_left (h true) hq']
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hbound (eta_nn hr hγ _))
  simp only [S, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [bill_eq hr hγ]
  ring

lemma glue {I : Type} [Fintype I] (hr : 1 < r) (hγ : r < γ) (hl : r ≤ l)
    (d : ℕ) (w : I → ℝ) (a : I → Option Bool) (C : I → ℝ) (B : ℝ)
    (f : I → Word n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ b, ∑ i, (γ^width1 (a i) * (w i * lit (a i) b)) * C i ≤ B)
    (hs : ∀ i, weightedMass l (f i) ≤ C i)
    (hrec : ∀ i, Conical (d+1-width1 (a i)) (fun y => cutFourier (d+1-width1 (a i)) (f i) y +
      eta γ r (d+1-width1 (a i)) * C i)) :
    Conical (d+1) (fun z => cutFourier (d+1) (fun x => ∑ i, w i * pre (a i) (f i) x) z +
      eta γ r (d+1) * B) := by
  let R (z : Word (n+1)) := eta γ r (d+1) * B - ∑ i, w i * bill γ r d (a i) (C i) (z 0)
  have hR : Conical (d+1) R := by
    refine .localTerm {0} (by simp) _ (fun x => sub_nonneg.mpr (billed hr hγ d w a C B h (x 0))) ?_
    intro x y he
    unfold R
    rw [he 0 (by simp)]
  have hsum := Conical.sum univ
    (fun i z => w i * (cutFourier (d+1) (pre (a i) (f i)) z + bill γ r d (a i) (C i) (z 0)))
    (fun i => Conical.scale (hw i) (branch d (a i) hr hl (hs i) (hrec i)))
  convert Conical.add hsum hR using 1
  funext z
  rw [cut_sum w (fun i => pre (a i) (f i))]
  simp only [R, mul_add, sum_add_distrib, add_assoc, add_sub_cancel]

lemma profile_nn (G : Gadget X Y) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (z : Word n) :
    0 ≤ profile G (fun x y => u x * v y) z := by
  apply expect_nonneg
  intro x _
  apply expect_nonneg
  intro y _
  refine mul_nonneg (mul_nonneg (hu x) (hv y)) (prod_nonneg ?_)
  intro i _
  rcases G.sign (x i) (y i) with h|h <;> cases hb : z i <;> norm_num [sgn, h]

lemma cut_zero (f : Word n → ℝ) (z : Word n) :
    cutFourier 0 f z = 𝔼 x, f x := by
  simp [cutFourier, fourier, chi]

lemma np_nn {α : Type} [Fintype α] (p : ℝ) (u : α → ℝ) : 0 ≤ normp p u :=
  Real.rpow_nonneg (expect_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma clip_single [Nonempty X] [Nonempty Y] {G : Gadget X Y}
    (hr : 1 < r) (hγ : r < γ) (hl : r ≤ l)
    (S : Step G γ p) (L : FourierBudget G l p)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (d : ℕ) :
    Conical d (fun z => cutFourier d (profile G (fun x y => u x * v y)) z +
      eta γ r d * (normp p u * normp p v)) := by
  have hnn : 0 ≤ eta γ r d * (normp p u * normp p v) :=
    mul_nonneg (eta_nn hr hγ d) (mul_nonneg (np_nn _ _) (np_nn _ _))
  induction n generalizing d with
  | zero =>
    have h (f : Word 0 → ℝ) (x : Word 0) : cutFourier d f x = f x := by
      simp [cutFourier, fourier, chi, Subsingleton.elim (default : Mask 0) ∅]
      exact congrArg f (Subsingleton.elim _ _)
    simp_rw [h]
    exact .localTerm ∅ (by simp) _ (fun _ => add_nonneg (profile_nn G u v hu hv _) hnn)
      (fun x y _ => by rw [Subsingleton.elim x y])
  | succ n ih =>
    cases d with
    | zero =>
      simp_rw [cut_zero]
      exact .const (add_nonneg (expect_nonneg fun _ _ => profile_nn G u v hu hv _) hnn)
    | succ d =>
      let U := fun (x : Fin n → X) a => u (Fin.cons a x)
      let V := fun (y : Fin n → Y) b => v (Fin.cons b y)
      obtain ⟨D⟩ := S U V (fun _ _ => hu _) (fun _ _ => hv _)
      let := D.fin
      let f (i : D.I) := profile G (fun x y => D.A i x * D.B i y)
      have he : profile G (fun x y => u x * v y) =
          fun z => ∑ i, D.w i * pre (D.a i) (f i) z := by
        funext z
        obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
        change profile G _ (Fin.cons b t) = _
        rw [Signed.profile_cons]
        change profile G (fun x y => 𝔼 a, 𝔼 j, U x a * V y j * (1 + sgn b * G.g a j)) t = _
        simp_rw [D.eq b]
        rw [profile_sum]
        refine sum_congr rfl fun i _ => ?_
        change (D.w i * lit (D.a i) b) * f i t = D.w i * (lit (D.a i) b * f i t)
        ring
      rw [he, cons_norm, cons_norm]
      refine glue hr hγ hl d D.w D.a (fun i => normp p (D.A i) * normp p (D.B i))
        _ f D.hw D.cost (fun i => L _ _ (D.hA i) (D.hB i)) ?_
      intro i
      exact ih (D.A i) (D.B i) (D.hA i) (D.hB i) _
        (mul_nonneg (eta_nn hr hγ _) (mul_nonneg (np_nn _ _) (np_nn _ _)))

end Balanced.Positive
