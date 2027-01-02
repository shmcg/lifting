import Lifting.Strengthening.FourierCylinder
import Lifting.Strengthening.UniformGap
import Lifting.Strengthening.Uniform

/-! One rectangle for both uniform obstructions and the Fourier obstruction. -/
noncomputable section
namespace Arbitrary.Fourier
open Finset Filter
open Balanced (Word fourier sgn chi weightedMass)
open Balanced.Swap (DegreeLT)
open Balanced.Signed (tensorMean)
open scoped BigOperators
variable {n : ℕ}
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def Obstructs (G : Gadget X Y) : Prop :=
  ∃ U F : ℝ, 0 < U ∧ 0 < F ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
      (∀ x, u x = 0 ∨ u x = 1) ∧ (∀ y, v y = 0 ∨ v y = 1) ∧
      Uniform.Hard U (profile G (fun x y => u x * v y)) ∧
      Hard F (profile G (fun x y => u x * v y))

theorem unequal (G : Gadget X Y) (hne : row G false ≠ row G true) : Obstructs G := by
  obtain ⟨A,hA,hgap⟩ := Uniform.unequal G false hne
  obtain ⟨x₀,_,hx⟩ := exists_le_of_expect_le univ_nonempty (avg_mean G).le
  let R := 𝔼 x, ‖phase G x‖
  have hR : 1 < R := strict_phase G hne
  have hR' : 0 < R := by linarith
  have hx' : 0 < ‖phase G x₀‖ :=
    lt_of_lt_of_le (avg_pos G x₀) (by simpa [phase] using Complex.re_le_norm (phase G x₀))
  let k := (‖phase G x₀‖ / (Fintype.card X : ℝ))^6 / R^6 / 4
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨C,hC,hbig⟩ := large_mass hR hk
  refine ⟨10000000*A,C,by positivity,hC,?_⟩
  filter_upwards [hgap,hbig,eventually_ge_atTop 6] with n hg hb hn
  obtain ⟨h,T,hh,hh',hscale,hT,hl,hr⟩ := hg
  obtain ⟨e,he,hc⟩ := cylinder x₀ hn
  obtain ⟨u,hu,huT,hphase⟩ := select T e (phaseWord G) he hT
  have hf : ∀ z, |profile G (fun x _ => u x) z| ≤ 1 := by
    simpa only [mul_one] using Uniform.profile_abs G hu
      (v := fun _ => 1) (fun _ => Or.inr rfl)
  refine ⟨u,fun _ => 1,hu,fun _ => Or.inr rfl,?_⟩
  simp only [mul_one]
  constructor
  · apply Uniform.interior false A hh hh' hscale hf
    · have hpert := perturb G hne x₀ hx false (t := 1/2-h) (by linarith) (by linarith)
        hT hu he huT hc
      linarith
    · have hpert := perturb G hne x₀ hx false (t := 1/2+h) (by linarith) (by linarith)
        hu hT he (fun x h0 => (huT x h0).symm) hc
      linarith
  · apply hb _ hf
    have hval : (𝔼 x, e x * ‖phaseWord G x‖) = 4 * (k*R^n) := by
      simp only [phaseWord,norm_prod]
      rw [hc (fun x => ‖phase G x‖)]
      change _ * R^(n-6) = _
      rw [pow_sub₀ _ hR'.ne' hn]
      unfold k
      ring
    rw [hval] at hphase
    exact (le_of_mul_le_mul_left hphase (by norm_num)).trans (phase_bound G u)


omit [Nonempty X] [Nonempty Y] in
lemma transpose (G : Gadget X Y) (h : Obstructs G.flip) : Obstructs G := by
  obtain ⟨U,F,hU,hF,hN⟩ := h
  refine ⟨U,F,hU,hF,?_⟩
  filter_upwards [hN] with n hn
  obtain ⟨v,u,hv,hu,h₁,h₂⟩ := hn
  have he : profile G (fun x y => u x * v y) = profile G.flip (fun y x => v y * u x) := by
    funext z
    unfold profile
    rw [expect_comm]
    simp only [G.flip_dens,mul_comm (u _)]
  exact ⟨u,v,hu,hv,he.symm ▸ h₁,he.symm ▸ h₂⟩

lemma row_one (G : Gadget X Y) (h : row G false = row G true) (b : Bool) (x : X) :
    (𝔼 y, G.dens b x y) = 1 := by
  have he (y : Y) : G.edge b x y + G.edge (!b) x y = 1 := by
    cases b <;> cases hh : G.g x y <;> norm_num [Gadget.edge,hh]
  have hw (z : Bool) : G.freq z * (𝔼 y, G.dens z x y) = 𝔼 y, G.edge z x y := by
    rw [mul_expect]
    refine expect_congr rfl fun y _ => ?_
    exact mul_div_cancel₀ _ (G.freq_pos z).ne'
  have heq : G.freq b * row G b x + G.freq (!b) * row G (!b) x = 1 := by
    rw [row, row, hw, hw, ← expect_add_distrib]
    simp only [he, Fintype.expect_const]
  have hb : row G b = row G (!b) := by cases b; exact h; exact h.symm
  rw [← hb, ← add_mul, Nec.freq_sum, one_mul] at heq
  exact heq

lemma irregular (G : Gadget X Y) (h : ¬ Regular G) : Obstructs G := by
  by_cases hr : row G false = row G true
  · by_cases hc : row G.flip false = row G.flip true
    · exact False.elim (h ⟨row_one G hr,fun b y => by
        simpa only [G.flip_dens] using row_one G.flip hc b y⟩)
    · exact transpose G (unequal G.flip hc)
  · exact unequal G hr

end Arbitrary.Fourier
