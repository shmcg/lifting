import PCProof.FourierDegree
import PCProof.DualExtension
import PCProof.PCStart

/-!
# Linear degree for ordinary polynomial calculus over the rationals

Maintain vanishing of every signed moment of degree at most d. A variable
multiplication introduces one extra character, handled by extend_moment.
-/

namespace PCL
open Finset MvPolynomial TS
open scoped symmDiff
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (star : V → Finset I) (charge : V → ZMod 2)

noncomputable def TS.booleanEval (p : MvPolynomial I ℚ) (z : I → Bool) : ℚ :=
  eval (fun i => if z i then (1:ℚ) else 0) p

lemma TS.vanishing {d : ℕ} (hv : 4 ≤ Fintype.card V) (gap : ShoreGap star (3*d))
    {p : MvPolynomial I ℚ} (hp : PolynomialCalculus ℚ (Tseitin star charge) d p)
    (T : Finset I) (ht : T.card ≤ d) : moment star charge T (booleanEval p) = 0 := by
  induction hp generalizing T with
  | zero =>
    have he : booleanEval (I := I) 0 = 0 := by ext; simp [booleanEval]
    rw [he,map_zero]
  | axiomLine size valid => exact start_dual star charge hv gap size valid T ht
  | @add p q _ _ ih jh =>
    have he : booleanEval (p+q) = booleanEval p + booleanEval q := by
      funext z
      simp [booleanEval]
    rw [he,map_add,ih T ht,jh T ht,zero_add]
  | @scale p a _ ih =>
    have he : booleanEval (a • p) = a • booleanEval p := by
      funext z
      simp [booleanEval,MvPolynomial.smul_eq_C_mul]
    rw [he,map_smul,ih T ht,smul_zero]
  | @mulX p i _ hdeg ih =>
    have hsize : (T ∆ {i}).card ≤ d+1 :=
      (card_le_card symmDiff_subset_union).trans
        ((card_union_le _ _).trans (by simp; omega))
    have more := extend_moment star charge (f := booleanEval p) gap hdeg (eval_span le_rfl) ih _ hsize
    have m := ih T ht
    rw [moment_apply] at m more ⊢
    have he : (fun z => chi T z * booleanEval (X i * p) z) =
        (1/2 : ℚ) • ((fun z => chi T z * booleanEval p z) -
          (fun z => chi (T ∆ {i}) z * booleanEval p z)) := by
      funext z
      rw [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,chi_delta,chi_singleton]
      cases hz : z i <;> simp [booleanEval,hz]
      ring
    rw [he,map_smul,map_sub,m,more,sub_zero,smul_zero]

/-- No degree-d ordinary PC proof of 1 when every middle-sized shore has
boundary larger than 3d and no small shore of empty boundary has odd charge. -/
theorem tseitin_polynomial_calculus {d : ℕ} (hv : 4 ≤ Fintype.card V)
    (gap : ShoreGap star (3*d))
    (closed : ∀ S : Finset V, 3*S.card < Fintype.card V → cut star S = ∅ →
      ∑ v ∈ S, charge v = 0) :
    ¬ PolynomialCalculus ℚ (Tseitin star charge) d 1 := by
  intro hp
  have h := vanishing star charge hv gap hp ∅ (by simp)
  rw [moment_apply] at h
  have he : (fun z => chi (∅ : Finset I) z * booleanEval 1 z) =
      cube ℚ ∅ (fun _ => false) := by funext z; simp [cube,booleanEval]
  rw [he] at h
  obtain ⟨S,hs,hw⟩ := zero_witness star charge hv _ _ h
  obtain ⟨hs₁,hs₂⟩ := (visible_mem ..).1 hs
  have hem : cut star S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hi =>
    notMem_empty _ (hs₂ hi)
  exact hw (by simp [parity,closed S hs₁ hem])

theorem tseitin_pc_connected {d : ℕ} (hv : 4 ≤ Fintype.card V)
    (gap : ShoreGap star (3*d))
    (conn : ∀ S : Finset V, cut star S = ∅ → S = ∅ ∨ S = univ) :
    ¬ PolynomialCalculus ℚ (Tseitin star charge) d 1 := by
  apply tseitin_polynomial_calculus star charge hv gap
  intro S hS he
  rcases conn S he with rfl | rfl
  · simp
  · rw [card_univ] at hS
    omega

end PCL
