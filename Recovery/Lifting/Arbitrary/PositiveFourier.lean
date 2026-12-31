import Lifting.Arbitrary.Signed
import Lifting.Arbitrary.SignedMatrix

/-! Simultaneous choices of the exponent and the base for the exact
positive expansion and conical approximation in Fourier norm. -/
noncomputable section
namespace Arbitrary
open Finset Balanced.Positive
open Balanced (Word chi fourier)
open scoped BigOperators
variable {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

namespace Positive
variable {γ r p l : ℝ}

lemma profile_nn (G : Gadget X Y) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (z : Word n) :
    0 ≤ profile G (fun x y => u x * v y) z := by
  apply expect_nonneg
  intro x _
  apply expect_nonneg
  intro y _
  refine mul_nonneg (mul_nonneg (hu x) (hv y)) (prod_nonneg ?_)
  intro i _
  exact G.dens_nonneg _ _ _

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
        change profile G (fun x y => 𝔼 a, 𝔼 j, U x a * V y j * G.dens b a j) t = _
        simp_rw [D.eq b]
        rw [profile_sum]
        refine sum_congr rfl fun i _ => ?_
        change (D.w i * lit (D.a i) b) * f i t = D.w i * (lit (D.a i) b * f i t)
        ring
      rw [he, cons_norm, cons_norm]
      refine glue hr hγ hl d D.w D.a (fun i => normp p (D.A i) * normp p (D.B i))
        _ f D.hw D.cost (fun i => L _ _) ?_
      intro i
      exact ih (D.A i) (D.B i) (D.hA i) (D.hB i) _
        (mul_nonneg (eta_nn hr hγ _) (mul_nonneg (np_nn _ _) (np_nn _ _)))

variable [Nonempty X] [Nonempty Y]

lemma approx_all {G : Gadget X Y} {p γ r l : ℝ}
    (hr : 1 < r) (hγ : r < γ) (hl : r ≤ l)
    (S : Step G γ p) (L : FourierBudget G l p) :
    ConicalRecovery G r p (1 + 1/(γ-r)) := by
  intro n d ι _ M u v hu hv h
  let f (i : ι) := profile G (fun x y => u i x * v i y)
  let C (i : ι) := normp p (u i) * normp p (v i)
  let q (i : ι) (z : Word n) := cutFourier d (f i) z + eta γ r d * C i
  have he (z : Word n) : profile G M z = ∑ i, f i z := by
    simp only [f, profile, h, sum_mul, expect_sum_comm]
  refine ⟨(fun z => ∑ i, q i z), Conical.sum _ q
    (fun i => clip_single hr hγ hl S L (u i) (v i) (hu i) (hv i) d), ?_⟩
  have hq (i : ι) :
      (∑ s, |fourier (fun z => f i z - q i z) s|) ≤ (1 + 1/(γ-r))/r^d * C i :=
    error_bound d hr hγ hl (L (u i) (v i))
      (mul_nonneg (np_nn _ _) (np_nn _ _))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum (fun i _ => hq i))
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  simp only [fourier, he, ← sum_sub_distrib, sum_mul, expect_sum_comm]
  exact abs_sum_le_sum_abs _ _

end Positive

/-- The exact expansion and the Fourier approximation can be obtained at one
common p and one common base r > 1, for every word length and cutoff. -/
theorem recovery_of_pairing [Nonempty X] [Nonempty Y] {G : Gadget X Y}
    {Ω : Type} [Fintype Ω] {κ : ℝ} (hκ : 0 ≤ κ) (hlt : κ < 1) (P : Positive.Pairing G Ω κ) :
    ∃ p r B l : ℝ, 1 < p ∧ p < 2 ∧ 1 < r ∧ 0 < B ∧ 1 < l ∧
      PositiveRecovery G r p ∧ ConicalRecovery G r p B ∧ SignedRecovery G l := by
  obtain ⟨p,γ,l,hp,hp',hg,hl,S,L,H⟩ := Positive.calibrated hκ hlt P
  let r := (1 + min γ l)/2
  have hr : 1 < r := by unfold r; linarith [lt_min hg hl]
  have hγ : r < γ := by unfold r; linarith [min_le_left γ l]
  have hl' : r ≤ l := by unfold r; linarith [min_le_right γ l]
  have : 0 < γ-r := by linarith
  refine ⟨p,r,1+1/(γ-r),l,hp,hp',hr,by positivity,hl,?_,Positive.approx_all hr hγ hl' S L,H⟩
  intro n ι _ M u v hu hv h
  obtain ⟨E⟩ := Positive.factorization hp hg S M u v hu hv h
  let := E.fin
  refine ⟨⟨E.I,E.fin,E.s,E.c,E.nn,E.eq,?_⟩⟩
  intro z
  refine le_trans (sum_le_sum fun i _ => ?_) (E.price z)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hγ.le _)
    (mul_nonneg (E.nn _) (cube_nn _ _))

end Arbitrary
