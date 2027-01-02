import Lifting.Strengthening.FourierMass
/-! Evaluating the multilinear extension of a row profile at (i,...,i)
gives a lower bound on its absolute Fourier mass. -/
noncomputable section
namespace Arbitrary.Fourier
open Finset Filter
open Balanced (Word fourier sgn chi weightedMass)
open Balanced.Swap (DegreeLT)
open Balanced.Signed (tensorMean)
open scoped BigOperators
variable {n : ℕ}
variable {X Y : Type} [Fintype X] [Fintype Y]

def row (G : Gadget X Y) (b : Bool) (x : X) : ℝ := 𝔼 y, G.dens b x y
def avg (G : Gadget X Y) (x : X) := (row G false x + row G true x)/2
def dif (G : Gadget X Y) (x : X) := (row G false x - row G true x)/2
def phase (G : Gadget X Y) (x : X) : ℂ := (avg G x : ℂ) + (dif G x : ℂ)*Complex.I
def phaseWord (G : Gadget X Y) (x : Fin n → X) : ℂ := ∏ i, phase G (x i)

lemma row_expand (G : Gadget X Y) (b : Bool) (x : X) :
    (𝔼 y, G.dens b x y) = avg G x + dif G x * sgn b := by
  cases b <;> simp [avg,dif,row,sgn] <;> ring

lemma row_hat (G : Gadget X Y) (u : (Fin n → X) → ℝ) (S : Finset (Fin n)) :
    fourier (profile G (fun x _ => u x)) S =
      𝔼 x, u x * ((∏ i ∈ S, dif G (x i)) * ∏ i ∈ Sᶜ, avg G (x i)) := by
  have hm (z : Word n) : profile G (fun x _ => u x) z =
      𝔼 x, u x * ∏ i, (avg G (x i) + dif G (x i)*sgn (z i)) := by
    refine expect_congr rfl fun x _ => ?_
    rw [← mul_expect, tensorMean (fun i y => G.dens (z i) (x i) y)]
    simp_rw [row_expand]
  simp only [fourier,hm,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← mul_expect]
  exact congrArg (u x * ·) (affine_prod (fun i => avg G (x i)) (fun i => dif G (x i)) S)

theorem phase_bound (G : Gadget X Y) (u : (Fin n → X) → ℝ) :
    ‖𝔼 x, (u x : ℂ) * phaseWord G x‖ ≤
      (∑ S, |fourier (profile G (fun x _ => u x)) S|) := by
  let f := profile G (fun x _ => u x)
  have he : (𝔼 x, (u x : ℂ) * phaseWord G x) =
      ∑ S, (fourier f S : ℂ)*Complex.I^S.card := by
    simp only [f,row_hat,Complex.ofReal_expect,Complex.ofReal_mul,Complex.ofReal_prod,expect_mul]
    rw [← expect_sum_comm]
    refine expect_congr rfl fun x _ => ?_
    have hp : phaseWord G x =
        ∏ i, ((dif G (x i) : ℂ) * Complex.I + (avg G (x i) : ℂ)) := by
      unfold phaseWord phase
      exact prod_congr rfl fun i _ => add_comm _ _
    rw [hp,Fintype.prod_add,mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib,prod_const]
    ring
  rw [he]
  apply le_trans (norm_sum_le _ _)
  simp [norm_pow,Complex.norm_real,Real.norm_eq_abs,f]

lemma avg_pos [Nonempty Y] (G : Gadget X Y) (x : X) : 0 < avg G x := by
  have h := expect_pos (s := univ) (fun y _ => Nec.mix_pos G false
    (t := 1/2) (by norm_num) (by norm_num) x y) univ_nonempty
  simp only [Nec.mix,expect_add_distrib,← mul_expect,Bool.not_false] at h
  unfold avg row
  linarith

lemma avg_mean (G : Gadget X Y) : (𝔼 x, avg G x) = 1 := by
  simp only [avg,row,div_eq_mul_inv,← expect_mul,expect_add_distrib,G.dens_mean]
  norm_num

lemma strict_phase (G : Gadget X Y) (hne : row G false ≠ row G true) :
    1 < 𝔼 x, ‖phase G x‖ := by
  rw [← avg_mean G]
  apply expect_lt_expect
  · intro x _
    simpa [phase] using (Complex.re_le_norm (phase G x))
  · obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    refine ⟨x,mem_univ _,?_⟩
    rw [phase, Complex.norm_add_mul_I, Real.lt_sqrt (show 0 ≤ avg G x from div_nonneg (add_nonneg
      (expect_nonneg fun _ _ => G.dens_nonneg _ _ _) (expect_nonneg fun _ _ => G.dens_nonneg _ _ _))
      (by norm_num))]
    exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hx) (by norm_num)))

end Arbitrary.Fourier
