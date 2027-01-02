import Lifting.Revision.CliqueForm

/-! Endpoint for even cliques and upper bound at n²/4 for both parities. -/
noncomputable section
namespace CliquePSD
open Finset Balanced Balanced.Swap CliqueLP Matrix
open scoped BigOperators Classical MatrixOrder

variable {n r : ℕ}

lemma semidefinite_square :
    Factors (n:=n) (fun x y => H x y + ↑(n % 2) / 4) (3*n+1) := by
  let e : Fin (3*n+1) ≃ Feature n := (Fintype.equivFinOfCardEq
    (show Fintype.card (Feature n) = 3*n+1 by simp [Feature,Nat.mul_comm])).symm
  let a (x : Choice n) (i) := (1/2:ℝ) * left x (e i)
  let b (y : Cut n) (i) := right y (e i)
  refine ⟨fun x => Matrix.vecMulVec (a x) (star (a x)),
    fun y => Matrix.vecMulVec (b y) (star (b y)),
    fun _ => Matrix.posSemidef_vecMulVec_self_star _,
    fun _ => Matrix.posSemidef_vecMulVec_self_star _,fun x y => ?_⟩
  rw [square_trace]
  simp only [a,b,mul_assoc,← mul_sum]
  rw [Equiv.sum_comp e (fun j => left x j * right y j),features]
  unfold H cap value
  ring

theorem common_square (n : ℕ) : CommonSDP n (↑(n%2)/4) (3*n+1) :=
  Factors.formulate semidefinite_square

private lemma even_H (hn : Even n) (x : Choice n) (y : Cut n) :
    H x y = (∑ i, sgn (selected x y i))^2 / 4 := by
  unfold H cap value
  rw [Nat.even_iff.mp hn, Nat.cast_zero]
  ring

private lemma balanced_word (hn : Even n) : ∃ z : Word n, ∑ i, sgn (z i) = 0 := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show n/2 ≤ (univ : Finset (Fin n)).card by simp; omega)
  let z : Word n := fun i => decide (i ∈ s)
  have hf : univ.filter (fun i => z i = true) = s := by ext i; simp [z]
  refine ⟨z,?_⟩
  rw [sum_signs,hf,hs,sub_eq_zero]
  have he := Nat.even_iff.mp hn
  exact_mod_cast (show n = 2 * (n/2) by omega)

private def flipOne (z : Word n) (i : Fin n) (u : V) : Cut n :=
  fun j v => if j = i ∧ v = u then !(z j) else z j

private lemma flipSlack (hn : Even n) (z : Word n) (hz : ∑ i, sgn (z i) = 0)
    (x : Choice n) (i : Fin n) (u : V) :
    H x (flipOne z i u) = if x i = u then 1 else 0 := by
  rw [even_H hn]
  have e (j) : sgn (selected x (flipOne z i u) j) =
      sgn (z j) - if j = i then (if x i = u then 2 * sgn (z i) else 0) else 0 := by
    by_cases h : j = i
    · subst j
      by_cases hu : x i = u
      · cases he : z i <;> norm_num [selected,flipOne,hu,he,sgn]
      · simp [selected,flipOne,hu]
    · simp [selected,flipOne,h]
  simp only [e,sum_sub_distrib,hz,sum_ite_eq',mem_univ,ite_true]
  by_cases hu : x i = u <;> cases he : z i <;> norm_num [hu,he,sgn]

private def testRow (j : Feature n) : Choice n := fun i =>
  encode.symm (match j with
    | none => none
    | some (k,t) => if i = k then some t else none)

private def testCut (z : Word n) (i₀ : Fin n) : Feature n → Cut n
  | none => flipOne z i₀ (encode.symm none)
  | some (k,t) => flipOne z k (encode.symm (some t))

/-- Single vertex flips yield one distinguished column and 3n more columns.
Their 3n+1 diagonal entries are 1. All off-diagonal entries outside the
distinguished column are 0. -/
theorem even_order_lower (hn : Even n) (hp : 0 < n)
    (h : Factors (H (n:=n)) r) : 3*n+1 ≤ r := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  obtain ⟨z,hz⟩ := balanced_word hn
  let i₀ : Fin n := ⟨0,hp⟩
  have bound := arrow_bound (ι:=Fin n × Fin 3) (fun i => A (testRow i))
    (fun j => B (testCut z i₀ j)) (fun _ => hA _) (fun _ => hB _)
  suffices Fintype.card (Fin n × Fin 3) + 1 ≤ r by simpa [Nat.mul_comm] using this
  apply bound
  · rintro (_|⟨j,t⟩) <;> rw [he] <;> simp [testCut,flipSlack hn z hz,testRow]
  · rintro (_|⟨j,t⟩) ⟨k,s⟩ hne
    · rw [he]; simp [testCut,flipSlack hn z hz,testRow]
    · rw [he]
      by_cases h : k = j
      · subst k
        have ht : t ≠ s := by intro e; subst s; exact hne rfl
        simp [testCut,flipSlack hn z hz,testRow,ht]
      · simp [testCut,flipSlack hn z hz,testRow,h]

/-- The minimum over common affine SDPs (with free equations) is exactly
3n+1 in the even case. This includes n = 2. -/
theorem common_even_exact (hn : Even n) (hp : 0 < n) :
    IsLeast {r | CommonSDP n 0 r} (3*n+1) := by
  constructor
  · simpa [Nat.even_iff.mp hn] using common_square n
  · intro r hr
    obtain ⟨z,hz⟩ := balanced_word hn
    apply even_order_lower hn hp
    refine CommonSDP.factors_of_tight hr (fun x => ⟨fun i _ => z i,?_⟩)
    rw [even_H hn]
    change (∑ i, sgn (z i))^2 / 4 = 0
    rw [hz]
    norm_num

end CliquePSD
