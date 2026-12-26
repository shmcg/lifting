module

public import Lifting.FourBit.Gadget
public import Lifting.FourBit.Algebra.AlgebraRecovery
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The simultaneous weighted rank theorem and its application to search relations. -/

@[expose] public section
noncomputable section
namespace FourBit.Algebra
open Finset
variable {K X A N : Type*} [Field K] [Fintype X] [Fintype N] [DecidableEq N] [Fintype A]

theorem rank_decompose (M : Matrix X X K) :
    ∃ (u v : Fin M.rank → X → K), ∀ x y, M x y = ∑ i, u i x * v i y := by
  classical
  rw [← M.finrank_span_range_col]
  let V := Submodule.span K (Set.range M.col)
  let B := Module.finBasis K V
  let c (y : X) : V := ⟨M.col y, Submodule.subset_span (Set.mem_range_self y)⟩
  refine ⟨fun i => (B i).val, fun i y => B.repr (c y) i, ?_⟩
  intro x y
  have h := congrArg (fun z : V => (z.val : X → K) x) (B.sum_repr (c y))
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, mul_comm] using! h.symm

theorem recover_add (a b : Word N → K) (f : A → Word N → Word N → K) (z : Cube N) :
    recover a b (fun x y => ∑ i, f i x y) z = ∑ i, recover a b (f i) z := by
  unfold recover
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset A))]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

/-- Theorem 1.1 in squared form. The witness is a sum of explicit shifted
multilinear monomials. Width counts the number of distinct variables present. -/
theorem weightedRank {l : ℝ} (hl : 1 < l) (he : l^6 = l+1)
    (w : A → ℝ) (hw : ∀ j, 0 ≤ w j) (M : A → Matrix (Word N) (Word N) K) :
    ∃ (a b : Word N → K) (c : A → Term N → K),
      (∀ z, recover a b (fun _ _ => 1) z = 1) ∧
      (∀ j z, recover a b (M j) z =
        ∑ k : Term N, c j k *
          ∏ n ∈ univ.filter (fun n => 2 ≤ k n), ((bit (z n) : K) - 1)) ∧
      ∀ j k, c j k ≠ 0 →
        (w j)^2 * l ^ width k ≤ (∑ j, w j * (M j).rank)^2 := by
  classical
  choose u v uv using fun j => rank_decompose (M j)
  let J := Σ j : A, Fin (M j).rank
  obtain ⟨a,b,c,hn,hrec,hbound⟩ := algebraicRecovery hl he
    (fun t : J => w t.1) (fun t => hw t.1)
    (fun t => u t.1 t.2) (fun t => v t.1 t.2)
  refine ⟨a,b,fun j k => ∑ i, c ⟨j,i⟩ k,hn,?_,?_⟩
  · intro j z
    have eq : (M j : Word N → Word N → K) =
        fun x y => ∑ i, u j i x * v j i y := funext fun x => funext fun y => uv j x y
    rw [eq, recover_add a b (fun i x y => u j i x * v j i y)]
    simp_rw [show ∀ i, recover a b (fun x y => u j i x * v j i y) z =
      ∑ k, c ⟨j,i⟩ k *
        ∏ n ∈ univ.filter (fun n => 2 ≤ k n), ((bit (z n) : K) - 1)
      from fun i => hrec ⟨j,i⟩ z]
    rw [sum_comm]
    simp [sum_mul]
  · intro j k h
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
    simpa [J,Fintype.sum_sigma,mul_comm] using hbound ⟨j,i⟩ k hi


/-- Degree strictly below d, using the shifted squarefree monomial basis
of the cube. Complementing variables preserves the degree filtration. -/
def below (d : ℕ) (P : Cube N → K) : Prop :=
  P ∈ Submodule.span K {f : Cube N → K | ∃ t : Finset N, t.card < d ∧
    f = fun z => ∏ n ∈ t, ((bit (z n) : K) - 1)}

/-- A lower bound d on the Nullstellensatz degree of a search relation. -/
def hard (K : Type*) [Field K] (R : Cube N → A → Prop) (d : ℕ) : Prop :=
  ∀ P : A → Cube N → K, (∀ z, ∑ j, P j z = 1) →
    (∀ j z, ¬ R z j → P j z = 0) → ∃ j, ¬ below d (P j)

/-- A field tiling of the lifted relation has rank sum at least (√ℓ)^d.
The inequality is squared to avoid real square root conventions. -/
theorem tilingLift {l : ℝ} (hl : 1 < l) (he : l^6 = l+1)
    {R : Cube N → A → Prop} {d : ℕ} (hd : hard K R d)
    (M : A → Matrix (Word N) (Word N) K)
    (norm : ∀ x y, ∑ j, M j x y = 1)
    (valid : ∀ j x y, ¬ R (pi x y) j → M j x y = 0) :
    l ^ d ≤ (∑ j, ((M j).rank : ℝ))^2 := by
  obtain ⟨a,b,c,hn,hrec,hbound⟩ := weightedRank hl he (fun _ => 1)
    (fun _ => zero_le_one) M
  let P := fun j => recover a b (M j)
  have hp (z) : ∑ j, P j z = 1 := by
    unfold P
    rw [← recover_add a b (fun i x y => M i x y) z]
    simp_rw [norm]
    exact hn z
  have hv (j z) (h : ¬ R z j) : P j z = 0 := by
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    split
    · next eq => rw [valid j x y (by rwa [eq]), mul_zero]
    · exact zero_mul _
  obtain ⟨j,hj⟩ := hd P hp hv
  by_contra! ht
  apply hj
  let mon (k : Term N) : Cube N → K :=
    fun z => ∏ n ∈ univ.filter (fun n => 2 ≤ k n), ((bit (z n) : K) - 1)
  have eq : P j = ∑ k, c j k • mon k := by
    funext z
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon] using hrec j z
  rw [eq]
  apply Submodule.sum_mem
  intro k _
  by_cases h : c j k = 0
  · rw [h,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨univ.filter (fun n => 2 ≤ k n), ?_, rfl⟩
  by_contra! hle
  have hh : l ^ width k ≤ (∑ j, ((M j).rank : ℝ))^2 := by
    simpa using hbound j k h
  exact (not_le.mpr ht) ((pow_le_pow_right₀ hl.le hle).trans hh)


/-- Row and column encodings used by the analytic recovery files. -/
def rowCode : Fin 4 ≃ Pair where
  toFun := ![(true,true),(true,false),(false,true),(false,false)]
  invFun x := if x.1 then (if x.2 then 0 else 1) else (if x.2 then 2 else 3)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro ⟨x,y⟩; cases x <;> cases y <;> rfl

def colCode : Fin 4 ≃ Pair where
  toFun := ![(false,true),(true,true),(true,false),(false,false)]
  invFun x := if x.1 then (if x.2 then 1 else 2) else (if x.2 then 0 else 3)
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by rintro ⟨x,y⟩; cases x <;> cases y <;> rfl

theorem gadgetAgreement (x y : Fin 4) :
    G (rowCode x) (colCode y) = SOSLift.Gadget.bit x y := by
  fin_cases x <;> fin_cases y <;> rfl

end FourBit.Algebra
