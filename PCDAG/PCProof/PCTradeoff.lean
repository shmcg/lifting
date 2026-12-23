import PCProof.AllDegrees
import PCProof.PCAmplify
import PCProof.Lifting

/-!
# Arbitrary constants in the exponent

Group 3b Index selectors into one selector. The new table stores the
threshold of the corresponding 3b output bits. Simulate the expanded DAG
in cube calculus, then project the proof block by block.
-/
namespace PCAll.Block
open PCL Finset
variable {I Z : Type} {R : (I → Bool) → Z → Prop} {s b : ℕ}

/-- A table of threshold values is a legal Index table. This restriction
preserves the entire DAG, including the chosen children. -/
noncomputable def group (b k : ℕ) (P : Index (Fin (k^(3*b))) R s) :
    Index (Fin k) (fun x => R (out b x)) s :=
  let e : (Fin (3*b) → Fin k) ≃ Fin (k^(3*b)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin])
  let left (x : I × Fin (3*b) → Fin k) (i : I) := e (fun j => x (i,j))
  let right (y : I × Fin (3*b) → Fin k → Bool) (i : I) (u : Fin (k^(3*b))) :=
    bit b (fun j => y (i,j) (e.symm u j))
  { A := fun v => left ⁻¹' P.A v
    B := fun v => right ⁻¹' P.B v
    root := P.root
    rootA := by rw [P.rootA]; rfl
    rootB := by rw [P.rootB]; rfl
    step := by
      intro v
      rcases P.step v with ⟨a,h⟩|⟨u,w,hu,hw,h⟩
      · refine .inl ⟨a,?_⟩
        intro x hx y hy
        simpa only [left,right,Equiv.symm_apply_apply,out] using h (left x) hx (right y) hy
      · exact .inr ⟨u,w,hu,hw,fun _ hx _ hy => h _ hx _ hy⟩ }

variable [Fintype I] [DecidableEq I]

theorem compress {D : ℕ} {K : Type} [Field K] (hb : 0 < b)
    (p : Refutes K (fun x => R (out b x)) D) :
    PolynomialCalculus K R (D/b) 1 := by
  have h := lower (R := R) hb p (fun _ => false) (fun _ _ => rfl)
  have e : heavy b (∅ : Finset (I × Fin (3*b))) = ∅ := by
    apply card_eq_zero.mp
    exact Nat.eq_zero_of_le_zero (by simpa using heavy_card (I := I) hb ∅)
  rw [e] at h
  simpa only [boxPoly,prod_empty] using h.toPolynomialCalculus

end PCAll.Block

namespace PCAll
open PCL

/-- For integer a ≥ 1 the selector uses at most C a bits. A lower
bound d on PC degree forces more than 2^(a d) rectangle vertices.
Taking ceilings gives the corresponding tradeoff for real exponents. -/
theorem tradeoff :
    ∃ C : ℕ, ∀ a : ℕ, 1 ≤ a → ∃ q : ℕ, 0 < q ∧ q ≤ 2^(C*a) ∧
      ∀ (I Z K : Type) [Fintype I] [DecidableEq I] [Field K]
        (R : (I → Bool) → Z → Prop) (d : ℕ), 0 < d →
        (¬ PolynomialCalculus K R (d-1) 1) →
        ∀ s, IndexDAG I Z (Fin q) R s → 2^(a*d) < s := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m = 32768 := ⟨_,rfl⟩
  have hm' : 0 < m := by omega
  let k := 2*m*2^m
  have hk : 0 < k := by unfold k; positivity
  refine ⟨Nat.clog 2 k * (3*768),?_⟩
  intro a ha
  let b := 768*a
  have hb : 0 < b := by unfold b; omega
  refine ⟨k^(3*b),by positivity,?_,?_⟩
  · have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) k) (3*b)
    rw [←pow_mul] at h
    simpa only [b,Nat.mul_assoc] using h
  intro I Z K _ _ _ R d hd lower s P
  apply lt_of_not_ge
  intro hs
  apply lower
  have h := Block.compress (R := R) hb (all_degrees_cubes hm K (Block.group b k P))
  apply h.weaken
  have bound : logSize s ≤ a*d+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ hs
  have hp : 0 < a*d := Nat.mul_pos ha hd
  have hlt : 256 * logSize s / b < d := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    rw [show d*b = 768*(a*d) by unfold b; ring]
    omega
  omega

end PCAll
