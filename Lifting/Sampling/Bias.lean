import Lifting.Sampling.BiasBasis
import Lifting.Sparse.Joint

/-!
# Budget of sparse squares under a biased product measure

The biased expansion of a degree-d root supported on m Walsh characters
has at most m·2^d terms. Both the Walsh norm of a basis element and the
sup norm of its dual are at most exponential in d. These give a budget
independent of the number of variables and of the number of roots.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset
open scoped BigOperators
open Balanced (Word fourier)
open Balanced.Swap (Masks DegreeLT)
open Arbitrary.Sparse (RootSupport SparseSOS Budget)

variable {X Y : Type} [Fintype X] [Fintype Y]

namespace Bias
variable {n d m : ℕ} (G : Gadget X Y)

lemma triangle (p : Word n → ℝ) :
    (∑ t, |fourier p t|) ≤ ∑ s, |coeff G p s| * (∑ t, |fourier (basis G s) t|) := by
  have he (t : Masks n) : fourier p t = ∑ s, coeff G p s * fourier (basis G s) t := by
    conv_lhs => rw [← funext (recover G p)]
    simp only [fourier, sum_mul, expect_sum_comm, mul_assoc, ← mul_expect]
  simp only [he, mul_sum, ← abs_mul]
  rw [sum_comm (f := fun s t => |coeff G p s * fourier (basis G s) t|)]
  exact sum_le_sum fun t _ => abs_sum_le_sum_abs _ _

lemma root_budget {K : ℝ} (hk : 1 ≤ K) (hK : ∀ b, |dual G b| ≤ K)
    {p : Word n → ℝ} (hp : DegreeLT (d+1) p) (hs : RootSupport m p) :
    (∑ t, |fourier p t|)^2 ≤
      (m:ℝ)^2 * ((2*K*2)^2)^d * (∑ z, base G z * p z ^ 2) := by
  obtain ⟨V,hv,hd,hz⟩ := coeff_support G hp hs
  have hμ (z : Word n) : 0 ≤ base G z := prod_nonneg fun _ _ => (G.freq_pos _).le
  let A := ∑ z, base G z * |p z|
  have ha : 0 ≤ A := sum_nonneg fun z _ => mul_nonneg (hμ z) (abs_nonneg _)
  have hA : A^2 ≤ ∑ z, base G z * p z ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ
      (fun z => √(base G z)) (fun z => √(base G z) * |p z|)
    simpa only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (hμ _), sq_abs, total G, one_mul]
      using h
  have hnorm : (∑ t, |fourier p t|) ≤ m * (2*K*2)^d * A := by
    refine (triangle G p).trans ?_
    calc
      _ = ∑ s ∈ V, |coeff G p s| * (∑ t, |fourier (basis G s) t|) := by
        symm
        exact sum_subset (subset_univ _) fun s _ h => by rw [hz s h, abs_zero, zero_mul]
      _ ≤ ∑ _ ∈ V, A * K^d * 2^d := by
        refine sum_le_sum fun s h => mul_le_mul ?_ ?_
          (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        · exact (coeff_norm G hK p s).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (hd s h)) ha)
        · exact (basis_norm G s).trans (pow_le_pow_right₀ (by norm_num) (hd s h))
      _ ≤ ((m:ℝ) * 2^d) * (A * K^d * 2^d) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by positivity)
      _ = _ := by simp only [mul_pow]; ring
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hnorm 2).trans ?_
  rw [mul_pow,mul_pow (m:ℝ),pow_right_comm (2*K*2) d 2]
  exact mul_le_mul_of_nonneg_left hA (by positivity)

end Bias

/-- A density normalized with respect to the product output law has
bounded total squared Walsh norm for every sparse SOS representation. -/
theorem sparse_budget (G : Gadget X Y) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {n d m : ℕ} {q : Word n → ℝ},
      SparseSOS (d+1) m q → (∑ z, base G z * q z) = 1 →
      Budget (d+1) q ((m:ℝ)^2 * D^d) := by
  let K := max 1 (max |Bias.dual G true| |Bias.dual G false|)
  have hk : 1 ≤ K := le_max_left _ _
  have hK (b) : |Bias.dual G b| ≤ K := by
    apply le_trans _ (le_max_right _ _)
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  refine ⟨(2*K*2)^2, one_le_pow₀ (by linarith), ?_⟩
  intro n d m q hq hn
  obtain ⟨J,t,p,hp,hs,he⟩ := hq.roots
  refine ⟨J,t,fun _ => 1,p,fun _ => zero_le_one,hp,?_,?_⟩
  · simpa only [one_mul] using he
  · simp only [one_mul]
    refine (sum_le_sum fun i _ => Bias.root_budget G hk hK (hp i) (hs i)).trans ?_
    rw [← mul_sum, sum_comm]
    simp only [← mul_sum, ← he, hn, mul_one, le_refl]

end Arbitrary.Sampling
