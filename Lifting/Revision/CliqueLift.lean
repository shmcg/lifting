import Lifting.Revision.CliqueCurve

/-! Lift a sparse Fourier root on the cube to one pair of real PSD
factors on the *full* instance-by-cut matrix. A character on S uses
one coordinate per assignment of the chosen vertices on S. -/
noncomputable section
namespace CliquePSD
open Finset Balanced Balanced.Swap CliqueLP
open scoped MatrixOrder BigOperators Classical

variable {n d m : ℕ} {η : ℝ}

lemma character_full (s : OddMid.Mask n) (x : Choice n) (y : Cut n) (a : ℝ) :
    (∑ u : (↥s → V), (if u = (fun j : ↥s => x j) then a else 0) *
      ∏ j : ↥s, sgn (y j (u j))) = a * chi s (selected x y) := by
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  unfold chi selected
  rw [← Finset.prod_attach s (fun i => sgn (y i (x i)))]
  rfl

theorem lift_approx (ho : Odd n) (s : Fin m → OddMid.Mask n) (a : Fin m → ℝ)
    (hd : ∀ i, (s i).card ≤ d)
    (he : ∀ z : Word n, (OddMid.signs z)^2 - 1 ≤ (∑ i, a i * chi (s i) z)^2 ∧
        (∑ i, a i * chi (s i) z)^2 ≤ (OddMid.signs z)^2 - η) :
    ∃ r, NearOrder n η r ∧ r ≤ m*4^d := by
  let I := Σ i : Fin m, (↥(s i) → V)
  let r := Fintype.card I
  let e : Fin r ≃ I := (Fintype.equivFin I).symm
  let A (x : Choice n) (j : I) := if j.2 = (fun k : ↥(s j.1) => x k) then a j.1 / 2 else 0
  let B (y : Cut n) (j : I) := ∏ k : ↥(s j.1), sgn (y k (j.2 k))
  let R (z : Word n) := ∑ i, a i * chi (s i) z
  refine ⟨r,⟨fun x y => (R (selected x y))^2 / 4,?_,?_⟩,?_⟩
  · intro x y
    rw [H_eq ho]
    obtain ⟨hl,hu⟩ := he (selected x y)
    unfold OddMid.signs at hl hu
    unfold R
    constructor <;> linarith
  · refine ⟨fun x => Matrix.vecMulVec (A x ∘ e) (star (A x ∘ e)),
      fun y => Matrix.vecMulVec (B y ∘ e) (star (B y ∘ e)),
      fun _ => Matrix.posSemidef_vecMulVec_self_star _,
      fun _ => Matrix.posSemidef_vecMulVec_self_star _,fun x y => ?_⟩
    rw [square_trace]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp e (fun j => A x j * B y j),Fintype.sum_sigma]
    simp only [A,B,character_full]
    have h : ∑ i, a i / 2 * chi (s i) (selected x y) = R (selected x y) / 2 := by
      simp only [div_mul_eq_mul_div, ← sum_div,R]
    rw [h]; ring
  · simp only [r,I,Fintype.card_sigma,Fintype.card_fun,Fintype.card_coe,
      V,Fintype.card_prod,Fintype.card_bool,show 2*2=4 by rfl]
    calc
      _ ≤ ∑ _ : Fin m, 4^d := sum_le_sum fun i _ => Nat.pow_le_pow_right (by decide) (hd i)
      _ = _ := by simp

end CliquePSD
