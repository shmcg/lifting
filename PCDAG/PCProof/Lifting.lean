import PCProof.Assemble
import PCProof.Parameters
import PCProof.PolySyntax
import PCProof.Cover
import PCProof.Prune

/-! # The constant-size Index lifting theorem

The reciprocal formulation works with natural-number parameters. A real
degree fraction follows by an Archimedean choice of the denominator.
-/
namespace PCL

variable {I Z : Type} [Fintype I] [DecidableEq I]

abbrev IndexDAG (I Z Q : Type) (R : (I → Bool) → Z → Prop) (s : ℕ) :=
  RectDAG (I → Q) (I → Q → Bool) Z (fun x y => R (fun i => y i (x i))) s

/-- Changing the names of the addresses preserves every cover. -/
def reindex {Q Q' : Type} {R : (I → Bool) → Z → Prop} {s : ℕ}
    (e : Q ≃ Q') (P : IndexDAG I Z Q' R s) : IndexDAG I Z Q R s where
  root := P.root
  A v := (fun x i => e (x i)) ⁻¹' P.A v
  B v := (fun y i j => y i (e.symm j)) ⁻¹' P.B v
  rootA := by rw [P.rootA]; rfl
  rootB := by rw [P.rootB]; rfl
  step := by
    intro v
    rcases P.step v with ⟨z,hz⟩ | ⟨a,b,ha,hb,cov⟩
    · refine Or.inl ⟨z,?_⟩
      intro x hx y hy
      simpa only [Equiv.symm_apply_apply] using
        hz (fun i => e (x i)) hx (fun i j => y i (e.symm j)) hy
    · exact Or.inr ⟨a,b,ha,hb,fun x hx y hy =>
        cov (fun i => e (x i)) hx (fun i j => y i (e.symm j)) hy⟩

/-- One alphabet, chosen before the length, field, relation, and DAG. -/
theorem lifting_reciprocal (a : ℕ) (ha : 0 < a) :
    ∃ q : ℕ, 0 < q ∧ ∀ (I Z K : Type) [Fintype I] [DecidableEq I] [Field K]
      (R : (I → Bool) → Z → Prop) (s : ℕ),
      2*a ≤ Fintype.card I → s ≤ 2^Fintype.card I →
      IndexDAG I Z (Fin q) R s → Refutes K R (Fintype.card I / a) := by
  let k := 2^(64*a)
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨m,hm,cover⟩ := quant_cover (16*a*k) (by positivity)
  letI : NeZero m := ⟨hm.ne'⟩
  refine ⟨k*m, Nat.mul_pos hk hm, ?_⟩
  intro I Z K _ _ _ R s hn hs DAG
  let n := Fintype.card I
  let r := n / (16*a)
  let N := Fintype.card (I × Fin k)
  have hN : N = n * k := by simp [N,n]
  have hnk : n ≤ N := hN.symm ▸ Nat.le_mul_of_pos_right n hk
  have hpos : 0 < n := lt_of_lt_of_le (by omega : 0 < 2*a) hn
  have hnum : N ≤ 16*a*k*(r+1) := by
    rw [hN, mul_right_comm (16*a) k, mul_comm (16*a) (r+1)]
    apply Nat.mul_le_mul_right
    exact ((Nat.div_lt_iff_lt_mul (by omega : 0 < 16*a)).mp (Nat.lt_succ_self r)).le
  obtain ⟨e,he,hc⟩ := cover (I × Fin k) r s (hpos.trans_le hnk) hnum
    (hs.trans (Nat.pow_le_pow_right (by decide) hnk))
  obtain ⟨P,hP⟩ := prune (R := R) (reindex finProdFinEquiv DAG) he hc
  exact Assembly.assemble K P hk (Nat.div_le_div_left (by omega : a ≤ 16*a) ha)
    hP (count_budget ha hn hs (box_count hk r))

/-- Direct contrapositive for use with syntactic degree lower bounds. -/
theorem rectangle_lower (a : ℕ) (ha : 0 < a) :
    ∃ q : ℕ, 0 < q ∧ ∀ (I Z K : Type) [Fintype I] [DecidableEq I] [Field K]
      (R : (I → Bool) → Z → Prop), 2*a ≤ Fintype.card I →
      (¬ PolynomialCalculus K R (Fintype.card I / a) 1) →
      ∀ s, IndexDAG I Z (Fin q) R s → 2^Fintype.card I < s := by
  obtain ⟨q,hq,h⟩ := lifting_reciprocal a ha
  refine ⟨q,hq,?_⟩
  intro I Z K _ _ _ R hn lower s D
  exact lt_of_not_ge fun hs => lower (h I Z K R s hn hs D).toPolynomialCalculus

omit [Fintype I] [DecidableEq I] in
theorem PolynomialCalculus.weaken {K : Type} [Field K] {R : (I → Bool) → Z → Prop}
    {D D' : ℕ} {p : MvPolynomial I K} (hp : PolynomialCalculus K R D p)
    (hle : D ≤ D') : PolynomialCalculus K R D' p := by
  induction hp with
  | zero => exact .zero
  | axiomLine h v => exact .axiomLine (h.trans hle) v
  | add _ _ p q => exact .add p q
  | scale a _ p => exact .scale a p
  | mulX i _ h p => exact .mulX i p (h.trans_le hle)

/-- Constant-gadget lifting from ordinary polynomial calculus. The valid
subcube axioms and all rules use MvPolynomial. No Boolean reductions are used. -/
theorem lifting (α : ℝ) (hα : 0 < α) :
    ∃ q n₀ : ℕ, 0 < q ∧ ∀ (I Z K : Type) [Fintype I] [DecidableEq I] [Field K]
      (R : (I → Bool) → Z → Prop) (s : ℕ),
      n₀ ≤ Fintype.card I → s ≤ 2^Fintype.card I →
      IndexDAG I Z (Fin q) R s →
      PolynomialCalculus K R ⌊α * (Fintype.card I : ℝ)⌋₊ 1 := by
  obtain ⟨a,ha⟩ := exists_nat_one_div_lt hα
  obtain ⟨q,hq,h⟩ := lifting_reciprocal (a+1) (Nat.succ_pos a)
  refine ⟨q,2*(a+1),hq,?_⟩
  intro I Z K _ _ _ R s hn hs A
  apply (h I Z K R s hn hs A).toPolynomialCalculus.weaken
  apply Nat.le_floor
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_add, Nat.cast_one, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right ha.le (by positivity)

end PCL
