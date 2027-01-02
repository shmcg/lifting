import Lifting.Analytic.SlackModel
import Lifting.Strengthening.FixedSeparate

/-!
# The exact even clique endpoint

We work with arbitrary common affine SDP formulations, including free
equations and auxiliary variables. We use the existing SDP factorization
theorem on a padded objective table, without postulating dual certificates.
A triangular pattern forces at least one independent vector per diagonal
entry, even when the PSD factors are singular.
-/

noncomputable section
namespace CliquePSD
open Finset Balanced Balanced.Swap CliqueLP Matrix
open scoped BigOperators Classical MatrixOrder

variable {n r : ℕ}

/-- Common SDP with order r, arbitrary free affine equations and a single
common embedding of all actual cuts. The pointwise bound is before rounding. -/
def CommonSDP (n : ℕ) (a : ℝ) (r : ℕ) : Prop :=
  ∃ (p e : ℕ) (A : (Fin p → ℝ) →ᵃ[ℝ] Mat (Fin r))
    (eqn : (Fin p → ℝ) →ᵃ[ℝ] (Fin e → ℝ))
    (obj : Choice n → ((Fin p → ℝ) →ᵃ[ℝ] ℝ)) (pt : Cut n → Fin p → ℝ),
    (∀ y, eqn (pt y) = 0 ∧ (A (pt y)).PosSemidef) ∧
    (∀ x y, obj x (pt y) = (crossing x y).card) ∧
    ∀ t, eqn t = 0 → (A t).PosSemidef → ∀ x, obj x t ≤ ↑(n^2 / 4 : ℕ) + a

private theorem word_retract (X : Type) [Fintype X] [Nonempty X] :
    ∃ (d : ℕ) (code : X → Word d) (decode : Word d → X),
      ∀ x, decode (code x) = x := by
  let e := Fintype.equivFin X
  let f : X → Word (Fintype.card X) := fun x i => decide (i = e x)
  have hf : Function.Injective f := by
    intro x y h
    have hh := congrFun h (e x)
    simpa [f] using hh
  exact ⟨_, f, Function.invFun f, Function.leftInverse_invFun hf⟩

/-- Putting the points on a large enough Boolean cube lets us use
the word-indexed formulation theorem unchanged. -/
theorem CommonSDP.certificate {a : ℝ} (h : CommonSDP n a r) :
    ∃ (A : Choice n → Mat (Fin r)) (B : Cut n → Mat (Fin r)) (c : Choice n → ℝ),
      (∀ x, (A x).PosSemidef) ∧ (∀ y, (B y).PosSemidef) ∧ (∀ x, 0 ≤ c x) ∧
      ∀ x y, H x y + a = (A x * B y).trace + c x := by
  obtain ⟨p,e,P,eqn,obj,pt,hpt,hobj,hvalid⟩ := h
  obtain ⟨d,f,g,hg⟩ := word_retract (Choice n × Cut n)
  let F : Word d → Word d → ℝ := fun y x => value (g x).1 (g y).2
  have hF : Arbitrary.Fixed.CommonSDP r F (cap n a) := by
    refine ⟨p,e,P,eqn,fun y => pt (g y).2,fun x => obj (g x).1,
      fun y => hpt _,fun y x => ?_,fun t he hp x => ?_⟩
    · exact (hobj _ _).trans (value_eq_edges _ _).symm
    · rw [cap_eq_floor]
      exact hvalid t he hp _
  obtain ⟨U,V',w,hU,hV,hw,he⟩ := Arbitrary.Fixed.sdp_cert hF
  let ix (x : Choice n) := f (x,fun _ _ => false)
  let iy (y : Cut n) := f ((fun _ => (false,false)),y)
  refine ⟨fun x => V' (ix x), fun y => U (iy y), fun x => w (ix x),
    fun x => hV _, fun y => hU _, fun x => hw _, fun x y => ?_⟩
  rw [trace_mul_comm, ← he (iy y) (ix x)]
  simp only [F,ix,iy,hg,H,cap]
  ring

private lemma square_expansion (A B : Mat (Fin r)) :
    (Aᴴ * A * (B * Bᴴ)).trace = ∑ i, ∑ j, ((A * B) i j)^2 := by
  have h : (Aᴴ * A * (B * Bᴴ)).trace = (A * B * (A * B)ᴴ).trace := by
    rw [conjTranspose_mul, Matrix.mul_assoc Aᴴ,trace_mul_comm Aᴴ]
    simp only [Matrix.mul_assoc]
  rw [h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    conjTranspose_apply, star_trivial, sq]

private lemma root (A : Mat (Fin r)) (hA : A.PosSemidef) :
    ∃ D : Mat (Fin r), A = Dᴴ * D := by
  obtain ⟨D,hD⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hA)
  exact ⟨D,hD⟩

lemma pairing_nonneg (A B : Mat (Fin r)) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨D,rfl⟩ := root A hA
  obtain ⟨E,rfl⟩ := root B hB
  have h := square_expansion D Eᴴ
  rw [conjTranspose_conjTranspose] at h
  rw [h]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

/-- If the optimum is attained by every instance, constants are unnecessary. -/
theorem CommonSDP.factors_of_tight (h : CommonSDP n 0 r)
    (ht : ∀ x : Choice n, ∃ y, H x y = 0) : Factors (H (n:=n)) r := by
  obtain ⟨A,B,c,hA,hB,hc,h⟩ := h.certificate
  refine ⟨A,B,hA,hB,fun x y => ?_⟩
  obtain ⟨z,hz⟩ := ht x
  have e := h x z
  rw [hz] at e
  linarith [hc x,h x y,pairing_nonneg _ _ (hA x) (hB z)]

private def linPair (A : Mat (Fin r)) : Mat (Fin r) →ₗ[ℝ] ℝ where
  toFun B := (A * B).trace
  map_add' B C := by rw [Matrix.mul_add,trace_add]
  map_smul' a B := by rw [Matrix.mul_smul,trace_smul]; rfl

/-- A PSD factorization gives a common affine SDP on the full cone. -/
theorem Factors.formulate {a : ℝ}
    (h : Factors (n:=n) (fun x y => H x y + a) r) : CommonSDP n a r := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  let L := (Module.finBasis ℝ (Mat (Fin r))).equivFun
  let P := L.symm.toAffineEquiv.toAffineMap
  let obj (x : Choice n) := AffineMap.const ℝ (Fin (Module.finrank ℝ (Mat (Fin r))) → ℝ)
    (cap n a) - (linPair (A x)).toAffineMap.comp P
  refine ⟨_,0,P,0,obj,fun y => L (B y),fun y => ⟨rfl,?_⟩,?_,?_⟩
  · change (L.symm (L (B y))).PosSemidef
    rw [L.symm_apply_apply]
    exact hB y
  · intro x y
    change cap n a - (A x * L.symm (L (B y))).trace = _
    rw [L.symm_apply_apply, he, ← value_eq_edges]
    unfold H cap
    ring
  · intro t _ ht x
    change cap n a - (A x * P t).trace ≤ _
    rw [← cap_eq_floor]
    exact sub_le_self _ (pairing_nonneg _ _ (hA x) ht)

section Minor

variable {ι : Type} [Fintype ι]

private lemma independent_of_arrow (a b : Option ι → Fin r → ℝ)
    (hd : ∀ i, a i ⬝ᵥ b i ≠ 0)
    (hz : ∀ i j, i ≠ some j → a i ⬝ᵥ b (some j) = 0) :
    LinearIndependent ℝ b := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw
  have h (i : Option ι) : ∑ j, w j * (a i ⬝ᵥ b j) = 0 := by
    have hc := congrArg (fun v => a i ⬝ᵥ v) hw
    simpa only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] using hc
  have h₀ : w none = 0 := by
    have e := h none
    rw [Fintype.sum_option] at e
    simp only [hz none _ (by simp), mul_zero, sum_const_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (hd none)
  rintro (_ | i)
  · exact h₀
  have e := h (some i)
  rw [Fintype.sum_option,h₀,zero_mul,zero_add,sum_eq_single i] at e
  · exact (mul_eq_zero.mp e).resolve_right (hd _)
  · intro j _ hj
    rw [hz _ _ (by simpa using Ne.symm hj),mul_zero]
  · simp

/-- A triangular minor with a distinguished first column witnesses a lower
bound on PSD order. Only the nonzero pattern is used. -/
theorem arrow_bound (A B : Option ι → Mat (Fin r))
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hd : ∀ i, (A i * B i).trace ≠ 0)
    (hz : ∀ i j, i ≠ some j → (A i * B (some j)).trace = 0) :
    Fintype.card ι + 1 ≤ r := by
  choose D hD using fun i => root (A i) (hA i)
  choose E hE using fun i => root (B i) (hB i)
  let U (i) (k) (m) := D i k m
  let V' (j) (l) (m) := (E j)ᴴ m l
  have hsum (i j) : (A i * B j).trace = ∑ k, ∑ l, (U i k ⬝ᵥ V' j l)^2 := by
    rw [hD,hE]
    have e := square_expansion (D i) (E j)ᴴ
    rw [conjTranspose_conjTranspose] at e
    exact e
  have hp (i) : ∃ k l, U i k ⬝ᵥ V' i l ≠ 0 := by
    by_contra! he
    apply hd i
    simp [hsum,he]
  choose k l he using hp
  have hi : LinearIndependent ℝ (fun i => V' i (l i)) := by
    apply independent_of_arrow (fun i => U i (k i)) _ he
    intro i j hij
    have hm := hz i j hij
    rw [hsum] at hm
    have h1 := (sum_eq_zero_iff_of_nonneg (fun u _ =>
      sum_nonneg fun v _ => sq_nonneg _)).mp hm (k i) (mem_univ _)
    have h2 := (sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg _)).mp h1
      (l (some j)) (mem_univ _)
    exact sq_eq_zero_iff.mp h2
  simpa [Module.finrank_fintype_fun_eq_card] using hi.fintype_card_le_finrank

end Minor

end CliquePSD
