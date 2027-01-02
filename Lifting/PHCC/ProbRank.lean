module

public import Lifting.PHCC.QueryDegree
public import Lifting.PHCC.Rank

/-! Pointwise approximation by low-rank matrices. -/

@[expose] public section

namespace PHCC
open Filter

/-- For each sufficiently large length, every random seed supplies a matrix
of the stated rank. At every input pair at least two thirds of seeds succeed. -/
def PLRank {X Y : Type} [Fintype X] [Fintype Y] (p : ℕ) [Fact p.Prime]
    (g : X → Y → Bool) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ d : ℕ → ℕ, PL d ∧ ∀ᶠ n in atTop,
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (P : Ω → Matrix (Fin n → X) (Fin n → Y) (ZMod p)),
      (∀ w, (P w).rank ≤ 2^(d n)) ∧
      ∀ x y, 3 * (∑ w, if P w x y = ((Lift g (F n) n x y).toNat : ZMod p)
        then 0 else 1) ≤ Fintype.card Ω

section Amplification
variable {X Y K : Type} [Fintype X] [Fintype Y] [Field K]

/-- A field homomorphism transports a rank factorization. -/
theorem rk_field_map {L : Type} [Field L] (φ : K →+* L) (A : Matrix X Y K) :
    Matrix.rank (Matrix.of fun x y => φ (A x y)) ≤ A.rank := by
  obtain ⟨u,v,h⟩ := rk_decompose A
  have h' := rk_bound (Matrix.of fun x y => φ (A x y)) (fun i x => φ (u i x))
    (fun i y => φ (v i y)) (by
      intro x y
      simp only [Matrix.of_apply,h,map_sum,map_mul])
  simpa only [Fintype.card_fin] using h'

theorem rank_maj3 (A B C : Matrix X Y K) (R : ℕ) (hR : 1 ≤ R)
    (ha : A.rank ≤ R) (hb : B.rank ≤ R) (hc : C.rank ≤ R) :
    Matrix.rank (Matrix.of fun x y => maj3 (A x y) (B x y) (C x y)) ≤ 4*R^3 := by
  let U := Matrix.of fun x y => A x y * B x y
  let V := Matrix.of fun x y => A x y * C x y
  let W := Matrix.of fun x y => B x y * C x y
  let T := Matrix.of fun x y => U x y * C x y
  have hu : U.rank ≤ R*R := (rk_pointwise_mul A B).trans (Nat.mul_le_mul ha hb)
  have hv : V.rank ≤ R*R := (rk_pointwise_mul A C).trans (Nat.mul_le_mul ha hc)
  have hw : W.rank ≤ R*R := (rk_pointwise_mul B C).trans (Nat.mul_le_mul hb hc)
  have ht : ((2:K) • T).rank ≤ R*R*R :=
    (rk_smul _ T).trans ((rk_pointwise_mul U C).trans (Nat.mul_le_mul hu hc))
  have he : (Matrix.of fun x y => maj3 (A x y) (B x y) (C x y)) =
      U+V+W-(2:K) • T := by
    ext x y
    simp only [U,V,W,T,Matrix.of_apply,maj3,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
    ring
  rw [he,pow_succ,pow_two]
  have h₁ := rk_add U V
  have h₂ := rk_add (U+V) W
  have h₃ := rk_sub (U+V+W) ((2:K) • T)
  have h₄ := Nat.le_mul_of_pos_right (R*R) hR
  omega

private def packed (P : X × Y → K) : Matrix X Y K := Matrix.of fun x y => P (x,y)

/-- Three extra bits in the rank exponent absorb the four terms of majority. -/
private def rankSeed (d : ℕ) (P : X × Y → K) : Prop :=
  3 ≤ d ∧ (packed P).rank ≤ 2^(d-3)

omit [Fintype X] [Fintype Y] in
private theorem seed_mono {a b : ℕ} {P : X × Y → K} (h : a ≤ b)
    (ha : rankSeed a P) : rankSeed b P :=
  ⟨ha.1.trans h,ha.2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

private theorem seed_maj {d : ℕ} {P Q R : X × Y → K}
    (hp : rankSeed d P) (hq : rankSeed d Q) (hr : rankSeed d R) :
    rankSeed (3*d) (fun z => maj3 (P z) (Q z) (R z)) := by
  have hd := hp.1
  refine ⟨by omega,?_⟩
  refine (rank_maj3 (packed P) (packed Q) (packed R) _ (Nat.one_le_pow _ _ (by decide))
    hp.2 hq.2 hr.2).trans ?_
  rw [← Nat.pow_mul, show 4 = (2:ℕ)^2 by decide, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Amplification

/-- Amplify an entrywise randomized rank approximation, then fix the seed
for any finite sample of input pairs and extend scalars to K. -/
theorem rank_sim (K : Type) [Field K] [DecidableEq K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} {f : X → Y → Bool}
    {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Matrix X Y (ZMod p)) (hG : ∀ w, (P w).rank ≤ 2^d)
    (he : ∀ x y, 3 * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1) ≤ Fintype.card Ω)
    (k : ℕ) {I : Type} [Fintype I] (r : I → X) (c : I → Y) :
    ∃ A : Matrix X Y K, A.rank ≤ 2^(108*(k+1)^2*(d+3)) ∧
      2^k * (∑ i, if A (r i) (c i) = ((f (r i) (c i)).toNat : K)
        then 0 else 1) ≤ Fintype.card I := by
  let Q (w : Ω) (z : X × Y) := P w z.1 z.2
  have hQ (w : Ω) : rankSeed (d+3) (Q w) := by
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_cancel]
    exact hG w
  obtain ⟨B,hB,hE⟩ := boost_fix rankSeed seed_mono seed_maj (fun z => f z.1 z.2)
    (d+3) k Q hQ (fun z => he z.1 z.2) (fun i => (r i,c i))
  let φ := ZMod.castHom (show p ∣ p from dvd_refl _) K
  refine ⟨_, (rk_field_map φ (packed B)).trans
    (hB.2.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))), ?_⟩
  refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)).trans hE
  intro i _
  by_cases h : B (r i,c i) = ((f (r i) (c i)).toNat : ZMod p)
  · simp [packed,h]
  · simp only [h,ite_false]
    split <;> omega

end PHCC

/-!
# Pointwise rank simulation of rectangle circuits

A circuit with fan-in W and depth d has at most W^d leaves after unfolding.
Use an ordinary input variable for each leaf. Each player computes their half
of each rectangle, so the resulting communication matrix is a submatrix of
an AND lift. This reduces the proof to the ordinary circuit simulation.
-/

namespace PHCC
open Filter

variable {X Y : Type} {n m W p d : ℕ}

/-- Rename the input variables of an ordinary circuit. -/
theorem QC.rename {f : Bits n → Bool} (h : QC p W d f) (e : Fin n → Fin m) :
    QC p W d (fun z : Bits m => f (fun j => z (e j))) := by
  induction h with
  | input d i => exact QC.input d (e i)
  | const d b => exact QC.const d b
  | neg _ ih => exact .neg ih
  | conj h f _ ih =>
    exact .conj h (fun i z => f i (fun j => z (e j))) ih
  | modp h hp f _ ih =>
    exact .modp h hp (fun i z => f i (fun j => z (e j))) ih
  | pad _ ih => exact .pad ih

namespace RankPointwise

/-- Allocate disjoint blocks to the children using their actual index type.
The remaining positions, if any, can take the constant value false. -/
private theorem pack {ι : Type} [Fintype ι] (hw : Fintype.card ι ≤ W)
    {f : ι → X → Y → Bool}
    (h : ∀ i, ∃ (A : X → Bits (W^d)) (B : Y → Bits (W^d)) (g : Bits (W^d) → Bool),
      QC p W d g ∧ ∀ x y, g (fun j => A x j && B y j) = f i x y) :
    ∃ (A : X → Bits (W^(d+1))) (B : Y → Bits (W^(d+1))) (g : ι → Bits (W^(d+1)) → Bool),
      (∀ i, QC p W d (g i)) ∧ ∀ i x y, g i (fun j => A x j && B y j) = f i x y := by
  choose A B g hg he using h
  have hcard : Fintype.card (ι × Fin (W^d)) ≤ Fintype.card (Fin (W^(d+1))) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.pow_succ']
    exact Nat.mul_le_mul_right _ hw
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let a (x : X) := Function.extend e (fun ij => A ij.1 x ij.2) (fun _ => false)
  let b (y : Y) := Function.extend e (fun ij => B ij.1 y ij.2) (fun _ => false)
  let G (i : ι) (z : Bits (W^(d+1))) := g i (fun j => z (e (i,j)))
  refine ⟨a, b, G, fun i => (hg i).rename (fun j => e (i,j)), ?_⟩
  intro i x y
  simp only [G, a, b, e.injective.extend_apply]
  exact he i x y

end RankPointwise

/-- Unfold the circuit and replace each rectangle occurrence by its own bit. -/
theorem RC.leaf_variables {f : X → Y → Bool} (h : RC p W d f) (hw : 1 ≤ W) :
    ∃ (A : X → Bits (W^d)) (B : Y → Bits (W^d)) (g : Bits (W^d) → Bool),
      QC p W d g ∧ ∀ x y, g (fun j => A x j && B y j) = f x y := by
  have hunit : Fintype.card Unit ≤ W := by simpa using hw
  induction h with
  | rect d u v =>
    let j : Fin (W^d) := ⟨0, pow_pos hw _⟩
    exact ⟨fun x _ => u x, fun y _ => v y, fun z => z j, QC.input d j, fun _ _ => rfl⟩
  | @neg d f _ ih =>
    obtain ⟨A,B,g,hg,he⟩ := RankPointwise.pack (f := fun _ : Unit => f) hunit (fun _ => ih)
    exact ⟨A,B,_,QC.neg (hg ()), fun x y => congrArg Bool.not (he () x y)⟩
  | @pad d f _ ih =>
    obtain ⟨A,B,g,hg,he⟩ := RankPointwise.pack (f := fun _ : Unit => f) hunit (fun _ => ih)
    exact ⟨A,B,_,QC.pad (hg ()), he ()⟩
  | @conj d ι _ hi f _ ih =>
    obtain ⟨A,B,g,hg,he⟩ := RankPointwise.pack hi ih
    refine ⟨A,B,_,QC.conj hi g hg, ?_⟩
    intro x y
    simp only [he]
  | @modp d ι _ hi hp f _ ih =>
    obtain ⟨A,B,g,hg,he⟩ := RankPointwise.pack hi ih
    refine ⟨A,B,_,QC.modp hi hp g hg, ?_⟩
    intro x y
    simp only [he]

variable [Fintype X] [Fintype Y] [Fact p.Prime]

omit [Fintype X] in
/-- Each matrix has bounded rank. Each input pair is answered incorrectly
by at most a 2^(-k) fraction of the seeds. -/
theorem rc_pointwise {b : ℕ} {f : X → Y → Bool} (k : ℕ) (hf : RC p (2^b) d f) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
      (∀ w, (P w).rank ≤ 2^((b*d+1)*(((p-1)*(k+d*(b+1)+1))^d))) ∧
      ∀ x y, 2^k * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω := by
  obtain ⟨A, B, g, hg, hgf⟩ := hf.leaf_variables (Nat.one_le_pow _ _ (by decide))
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := qc_degree (Fact.out : Nat.Prime p) k hg
  let H (w : Ω) : Matrix (Bits ((2^b)^d)) (Bits ((2^b)^d)) (ZMod p) :=
    Matrix.of fun u v => P w (fun j => u j && v j)
  refine ⟨Ω, hΩ, hne, fun w => (H w).submatrix A B, ?_, ?_⟩
  · intro w
    have hr : (H w).rank ≤ ((2^b)^d+1)^(((p-1)*(k+d*(b+1)+1))^d) :=
      degree_and_rank (RingHom.id (ZMod p)) (hP w)
    refine ((Matrix.rank_submatrix_le (H w) A B).trans hr).trans ?_
    rw [Nat.pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    rw [← Nat.pow_mul, Nat.pow_succ]
    have := Nat.one_le_pow (b*d) 2 (by decide)
    omega
  · intro x y
    have hh := he (fun j => A x j && B y j)
    rw [hgf] at hh
    exact hh

/-- A constant-depth quasipolynomial-size rectangle circuit with MOD p
gates has polylogarithmic log probabilistic rank over the prime field. -/
theorem rc_to_plrank (g : X → Y → Bool) (F : ℕ → ℕ → Bool)
    (b : ℕ → ℕ) (hb : PL b) (d : ℕ)
    (hc : ∀ᶠ n in atTop, RC p (2^(b n)) d (Lift g (F n) n)) :
    PLRank p g F := by
  have hdeg : PL (fun n => ((p-1)*(2+d*(b n+1)+1))^d) :=
    ((PL.const (p-1)).mul (((PL.const 2).add
      ((PL.const d).mul (hb.add (PL.const 1)))).add (PL.const 1))).pow d
  refine ⟨_, ((hb.mul (PL.const d)).add (PL.const 1)).mul hdeg, ?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := rc_pointwise 2 hn
  exact ⟨Ω, hΩ, hne, P, hP, fun x y =>
    (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans (he x y)⟩

end PHCC
