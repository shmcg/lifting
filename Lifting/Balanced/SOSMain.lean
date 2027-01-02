module

public import Lifting.Balanced.SOSApply
public import Lifting.Balanced.SOSEnd

@[expose] public section

/-!
# Characterization of sum-of-squares recovery

The uniform version makes the order of quantifiers explicit. The constants
are chosen from the one-letter contraction bound before fixing either alphabet.
-/
noncomputable section
open Finset Matrix
open scoped BigOperators
namespace Balanced
variable {X Y : Type} [Fintype X] [Fintype Y]

lemma Spectral.flip [Nonempty X] {G : Gadget X Y} {l : ℝ} (hs : Spectral G l) :
    Spectral G.flip l := by
  intro u
  let v (y : Y) := l * 𝔼 x, G.g x y * u x
  let w (x : X) := l * 𝔼 y, G.g x y * v y
  have h1 : (𝔼 x, w x ^ 2) ≤ 𝔼 y, v y ^ 2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hs v)
  have hm : (𝔼 x, w x) = 0 := by
    unfold w
    rw [← mul_expect, expect_comm]
    simp only [← expect_mul, G.col, zero_mul, expect_const_zero, mul_zero]
  have hp : (𝔼 x, w x * u x) = 𝔼 y, v y ^ 2 := by
    unfold w
    simp only [mul_assoc, ← mul_expect, expect_mul]
    rw [expect_comm]
    have he (y : Y) : l * (𝔼 x, G.g x y * (v y * u x)) = v y ^ 2 := by
      simp only [mul_left_comm (G.g _ _) (v y), ← mul_expect, mul_left_comm l (v y)]
      exact (sq _).symm
    rw [mul_expect]
    exact expect_congr rfl fun y _ => he y
  let m := 𝔼 x, u x
  have h0 : 0 ≤ (𝔼 x, (w x ^ 2 + u x ^ 2 + m^2 - 2 * (w x*u x) +
      (2*m)*w x - (2*m)*u x)) := by
    exact expect_nonneg fun x _ => by nlinarith [sq_nonneg (w x - u x + m)]
  simp only [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect,
    hp, hm] at h0
  change m ^ 2 + (𝔼 y, v y ^ 2) ≤ 𝔼 x, u x ^ 2
  unfold m at *
  linarith only [h0,h1]

theorem uniform_sos {l : ℝ} (hl : 1 < l) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (G : Gadget X Y),
      Spectral G l → SOSRecovery G C c := by
  have hr : Gadget.gapRate l < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using (Gadget.gapRate_bounds hl).2)
  obtain ⟨C,c,hC,hc,h⟩ := SmoothLift.smoothing_uniform hr
  refine ⟨C,c,hC,hc,?_⟩
  intro X Y _ _ _ _ G hs
  exact G.recover_of_estimate hl hs.flip hC (h (G.pairedSystem hl hs.flip) rfl)

theorem exists_sos_iff_rank [Nonempty X] [Nonempty Y] (G : Gadget X Y) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ SOSRecovery G C c) ↔
    2 ≤ (Matrix.of G.g).rank := by
  constructor
  · rintro ⟨C,c,_,hc,h⟩
    exact h.rank hc
  · intro hr
    obtain ⟨l,hl,hs⟩ := (exists_spectral_iff G).mpr ((not_factorable_iff_rank G).mpr hr)
    obtain ⟨C,c,hC,hc,h⟩ := uniform_sos hl
    exact ⟨C,c,hC,hc,h G hs⟩

end Balanced
