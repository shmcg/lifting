import Lifting.Sampling.Rank
import Lifting.Sampling.Protocol
import Lifting.Sampling.Lift

/-!
# Sampling a joint-support sum of squares

The amplitude keeps the root label private to Bob. Summing over this
label produces the square density and preserves the rank bound obtained
from the common Fourier support.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset
open Balanced (Word)
open Balanced.Swap (Masks)
open Arbitrary.Sparse (JointSOS)
open Gadget (unif)

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- An arbitrary law admits a single root when all masks are allowed. -/
theorem joint_all (G : Gadget X Y) {n : ℕ} {p : Word n → ℝ} (hp : Law p) :
    ∃ h, JointSOS (n+1) (Fintype.card (Masks n)) h ∧ (∀ z, base G z * h z = p z) := by
  let f (z : Word n) := Real.sqrt (p z / base G z)
  refine ⟨fun z => p z / base G z, ?_, fun z => mul_div_cancel₀ _ (base_pos G z).ne'⟩
  refine ⟨univ, Unit, inferInstance, fun _ => f, by simp, ?_, by simp, ?_⟩
  · intro _
    refine .depends univ (by simp) f ?_
    exact fun _ _ h => congrArg f (funext fun i => h i (mem_univ i))
  · intro z
    simp only [Fintype.sum_unique, f, Real.sq_sqrt (div_nonneg (hp.1 z) (base_pos G z).le)]

/-- Any normalized joint-support density yields a sampler for its lift. -/
theorem simulate [DecidableEq X] [DecidableEq Y] (G : Gadget X Y)
    {n d m q : ℕ} {h : Word n → ℝ} (hh : JointSOS (d+1) m h)
    (hn : (∑ z, base G z * h z) = 1) (hr : m * (max 2 (signTable G).rank)^d ≤ 2^q) :
    CanSample q (lift G (fun z => base G z * h z)) := by
  obtain ⟨U,J,_,p,hU,hp,hu,he⟩ := hh
  let c := Real.sqrt (unif (Fin n → X) * unif (Fin n → Y))
  let D := liftedAmplitude G p c
  have hd : D.rank ≤ 2^q :=
    (rank_lift G U p c hp hu).trans ((Nat.mul_le_mul_right _ hU).trans hr)
  have law (x : Fin n → X) (y : Fin n → Y) :
      lift G (fun z => base G z * h z) x y = ∑ j, D x (y,j)^2 := by
    have hc : c^2 = unif (Fin n → X) * unif (Fin n → Y) := by
      apply Real.sq_sqrt
      unfold unif
      positivity
    rw [lift_base_mul, he]
    simp only [D, liftedAmplitude, Matrix.of_apply, mul_pow, hc, mul_sum]
  have hD : (∑ x, ∑ y, D x y ^ 2) = 1 := by
    simp only [Fintype.sum_prod_type, ← law, sum_lift, hn]
  have hmeas : lift G (fun z => base G z * h z) = measure D id Prod.fst := by
    funext x y
    rw [law]
    simp [measure, Fintype.sum_prod_type, ite_and]
    rw [sum_comm (s := univ) (t := univ)]
    simp
  rw [hmeas]
  exact canSample_of_amplitude D id Prod.fst hd hD

end Arbitrary.Sampling
