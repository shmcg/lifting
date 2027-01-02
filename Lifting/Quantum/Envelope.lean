import Lifting.Quantum.Regular
noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap
open scoped MatrixOrder BigOperators
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {n : ℕ} {J R M : Type} [Fintype J] [Fintype R] [DecidableEq R]
  [Fintype M] [DecidableEq M] {ν L e : ℝ} {A : Table n R} {U V : Sq R}

lemma fullGram (F : Matrix J R ℝ) (B : Sq R) : (F*B)ᴴ * (F*B) = Bᴴ*(Fᴴ*F)*B := gram_mul F B
def Bank (n : ℕ) (ν L e : ℝ) :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (A : Table n R) (U : Sq R),
  U.PosDef → (∀ x, (A x).PosSemidef) → (∀ x, A x ≤ U) →
  ∃ (J : Type) (_ : Fintype J) (F : Frame n J R), Reg A F U ν L e

lemma bank (h : ∀ (R : Type) [Fintype R] [DecidableEq R] (A : Table n R),
    (∀ x, (A x).PosSemidef) → (∀ x, A x ≤ 1) →
    ∃ (J : Type) (_ : Fintype J) (F : Frame n J R), Reg A F 1 ν L e) :
    Bank n ν L e := by
  intro R _ _ A U hu hp ht
  let B := CFC.sqrt U
  have hB : IsUnit B := (CFC.isUnit_sqrt_iff _ hu.posSemidef.nonneg).mpr hu.isUnit
  have heq : U = Bᴴ * B := by
    rw [(CFC.sqrt_nonneg U).posSemidef.isHermitian.eq,CFC.sqrt_mul_sqrt_self U hu.posSemidef.nonneg]
  have hd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  let D := fun x => B⁻¹ᴴ * A x * B⁻¹
  have ht' (x) : D x ≤ 1 := by
    have hz := gram_dominated (ht x) B⁻¹
    rw [heq,← fullGram, Matrix.mul_nonsing_inv _ hd,conjTranspose_one,
      Matrix.one_mul] at hz
    exact hz
  obtain ⟨J,_,F,hF, P,hP,hr⟩ := h R D
    (fun x => (hp x).conjTranspose_mul_mul_same _) ht'
  let Q := fun k w => P k w * B
  have hQ (w t) : series Q t w = series P t w * B := by
    simp only [Q,series,poly,Matrix.sum_mul,Matrix.smul_mul]
  have dom {S : Sq R} {t : ℝ} (hS : S ≤ t • (1 : Sq R)) : Bᴴ * S * B ≤ t • U := by
    rw [heq,← Matrix.smul_mul,← Matrix.mul_one Bᴴ,Matrix.smul_mul,← Matrix.mul_smul]
    simpa only [Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul] using gram_dominated hS B
  refine ⟨J,inferInstance,fun w => F w * B,fun w => ?_,Q,⟨?_,?_,?_⟩,?_⟩
  · rw [fullGram,hF]
    simp only [avg,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]
    refine sum_congr rfl fun x _ => ?_
    have h1 : Bᴴ * B⁻¹ᴴ = 1 := by
      rw [← conjTranspose_mul,Matrix.nonsing_inv_mul _ hd,conjTranspose_one]
    unfold D
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h1,Matrix.one_mul,
      Matrix.nonsing_inv_mul_cancel_right _ _ hd]
  · intro k i j
    simp only [Q,Matrix.mul_apply]
    refine sum_closed _ .zero (fun _ _ => DegreeLT.add) univ
      (fun a w => P k w i a * B a j) fun a => ?_
    simp_rw [mul_comm _ (B a j)]
    exact .smul _ (hP.low k i a)
  · intro t h0 h1 w
    rw [hQ,gram_mul,heq]
    simpa only [Matrix.mul_one] using gram_dominated (hP.cap t h0 h1 w) B
  · intro k hk
    simpa only [Q,gram_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul]
      using dom (hP.decay k hk)
  · intro w
    rw [hQ,← Matrix.sub_mul,gram_mul]
    exact dom (hr w)

def dup (M : Type) [DecidableEq M] (U : Sq R) : Sq (R × M) :=
  Matrix.of fun a b => if a.2 = b.2 then U a.1 b.1 else 0
lemma dupQ (A : Sq R) (v : R × M → ℝ) :
    quad (dup M A) v = ∑ m, quad A (fun i => v (i,m)) := by
  simp only [quad,star_trivial,dotProduct,mulVec,dup,Matrix.of_apply,Fintype.sum_prod_type,
    ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [sum_comm]
lemma dupH (hu : U.IsHermitian) : (dup M U).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply,dup,Matrix.of_apply,star_trivial]
  simp only [eq_comm (a:=b.2)]
  split
  · simpa using congrFun (congrFun hu.eq a.1) b.1
  · rfl
lemma dupMono (h : U ≤ V) : dup M U ≤ dup M V := by
  rw [Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec]
  have he : dup M V - dup M U = dup M (V-U) := by ext; simp [dup]; split <;> simp
  rw [he]
  refine ⟨dupH (Matrix.le_iff.mp h).isHermitian,fun v => ?_⟩
  change 0 ≤ quad _ v
  rw [dupQ]
  exact sum_nonneg fun m _ => (posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp h)).2 _
lemma dupPD (h : U.PosDef) : (dup M U).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨dupH h.isHermitian,fun v hv => ?_⟩
  change 0 < quad _ v
  rw [dupQ]
  obtain ⟨⟨i,m⟩,hi⟩ := Function.ne_iff.mp hv
  exact sum_pos' (fun _ _ => (posSemidef_iff_dotProduct_mulVec.mp h.posSemidef).2 _)
    ⟨m,mem_univ _,(posDef_iff_dotProduct_mulVec.mp h).2 (fun he => hi (congrFun he i))⟩
lemma dupS (U : Sq R) (t : ℝ) : dup M (t • U) = t • dup M U := by
  ext; simp [dup,mul_ite]
lemma dupSum {W : Type} [Fintype W] (f : W → Sq R) :
    dup M (∑ i, f i) = ∑ i, dup M (f i) := by
  ext; simp only [dup,Matrix.of_apply,Matrix.sum_apply]; split <;> simp_all

lemma regDup {F : Frame n J R} (h : Reg A F U ν L e) :
    Reg (carry M A) (receive M F) (dup M U) ν L e := by
  obtain ⟨P,hp,hr⟩ := h.approx
  have hg (G : Frame n J R) (w) : gr (receive M G w) = dup M (gr (G w)) := by
    ext i j; exact receive_cross _ _ _ _ _
  have hs (w t) : series (fun k => receive M (P k)) t w = receive M (series P t) w := by
    ext i j
    simp only [series,poly,receive,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases he : i.2 = j.2 <;> simp [he]
  refine ⟨receiveFits h.fits,fun k => receive M (P k),⟨?_,?_,?_⟩,?_⟩
  · intro k i j
    simp only [receive,Matrix.of_apply]
    by_cases he : i.2 = j.2
    · simp only [he,ite_true]; exact hp.low _ _ _
    · simp only [he,ite_false]; exact .zero
  · intro t h0 h1 w
    rw [hs,hg]
    exact dupMono (hp.cap t h0 h1 w)
  · intro k hk
    simpa only [hg,dupSum,dupS] using dupMono (M:=M) (hp.decay k hk)
  · intro w
    rw [hs,show receive M F w - receive M (series P 1) w = receive M (F-series P 1) w by
      ext; simp [receive]; split <;> simp,hg,← dupS]
    exact dupMono (hr w)

lemma sendDom {T : Table n (R × M)} (hs : Sends A T) (hp : ∀ x, (T x).PosSemidef)
    (hu : U.PosDef) (ha : ∀ x, A x ≤ U) (x : Input n) :
    T x ≤ (Fintype.card M : ℝ) • dup M U := by
  let D (m : M) := (T x).submatrix (fun i => (i,m)) (fun j => (j,m))
  have he : ∑ m, D m = A x := by ext; rw [Matrix.sum_apply]; exact hs _ _ _
  have hd (m) : D m ≤ U :=
    (single_le_sum (f:=D) (fun j _ => ((hp x).submatrix _).nonneg) (mem_univ m)).trans
      (he.trans_le (ha x))
  obtain ⟨B,hB⟩ := residual _ (hp x).nonneg
  let F (m : M) := B.submatrix id (fun i => (i,m))
  have hf (m) : gr (F m) = D m := by
    unfold D
    rw [← hB]
    ext; rfl
  apply fromQuad (hp x).nonneg (ps (dupPD hu).posSemidef.nonneg (Nat.cast_nonneg _))
  intro v
  let u (m : M) (i : R) := v (i,m)
  have ev (j) : (B *ᵥ v) j = ∑ m, (F m *ᵥ u m) j := by
    rw [mulVec,dotProduct,Fintype.sum_prod_type,sum_comm]; rfl
  rw [← show gr B = _ from hB,quad_gr,qsmul,dupQ]
  simp_rw [ev]
  apply le_trans (b:=(Fintype.card M : ℝ) * ∑ m, quad (gr (F m)) (u m))
  · simp_rw [quad_gr]
    rw [sum_comm (f:=fun m j => ((F m *ᵥ u m) j)^2),Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : M => (1:ℝ)) (fun m => (F m *ᵥ u m) j)
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => qle ((hf m).trans_le (hd m)) _)
    (Nat.cast_nonneg _)
end Quantum
