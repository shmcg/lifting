import PCProof.PCProjection
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Conditional thinning in a row of the crossed Index gadget

Fix the first mask P. Thin its cells independently with probability 1/3
to get J. If J is nonempty, activate with probability b and then read one
uniform cell. We keep the unnormalized joint masses for J and the read
outcome, so there is no need to condition on null events.

The same insertion argument treats an inactive row and an active row with
prescribed read cell. In both cases the odds for an additional cell are at
least 1/5, yielding an inclusion probability at least 1/6.
-/

namespace PCAll.Thinning
open Finset
noncomputable section

variable {V : Type} [DecidableEq V]

/-- Likelihood of reading no cell or reading the indicated cell, given J. -/
def read (b : ℝ) (J : Finset V) : Option V → ℝ
  | none => if J = ∅ then 1 else 1 - b
  | some x => if x ∈ J then b / J.card else 0

theorem read_total (b : ℝ) (J : Finset V) :
    read b J none + (∑ x ∈ J, read b J (some x)) = 1 := by
  by_cases h : J = ∅
  · simp [h, read]
  have hJ : (J.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))
  have eq : ∑ x ∈ J, read b J (some x) = b := by
    calc
      _ = ∑ _x ∈ J, b / J.card := sum_congr rfl fun x hx => if_pos hx
      _ = b := by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hJ]
  rw [eq, read, if_neg h, sub_add_cancel]

variable {b : ℝ} {P U J : Finset V} {i : V}

theorem read_nonneg (hb : 0 ≤ b) (hb' : b ≤ 3/5) (J : Finset V) (x : Option V) :
    0 ≤ read b J x := by
  cases x with
  | none => rw [read]; split <;> linarith
  | some x => rw [read]; split <;> positivity

theorem read_insert (hb : 0 ≤ b) (hb' : b ≤ 3/5) (hi : i ∉ J) (x : Option V) :
    2 * read b J x ≤ 5 * read b (insert i J) x := by
  cases x with
  | none =>
    rw [read, read, if_neg (insert_nonempty _ _).ne_empty]
    split <;> linarith
  | some x =>
    by_cases hx : x ∈ J
    · have hc : (1 : ℝ) ≤ J.card :=
        by exact_mod_cast (card_pos.mpr ⟨x, hx⟩ : 0 < J.card)
      rw [read, read, if_pos hx, if_pos (mem_insert_of_mem hx),
        card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      have hp : (0 : ℝ) < J.card := by linarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hc hb]
    · have h := read_nonneg hb hb' (insert i J) (some x)
      rw [read, if_neg hx]
      linarith

/-- Joint mass of J and the read outcome x, conditional on P. -/
def joint (b : ℝ) (P : Finset V) (x : Option V) (J : Finset V) : ℝ :=
  weight (1/3) P J * read b J x

theorem joint_nonneg (hb : 0 ≤ b) (hb' : b ≤ 3/5) (P : Finset V)
    (x : Option V) (J : Finset V) : 0 ≤ joint b P x J :=
  mul_nonneg (weight_nonneg (by norm_num) (by norm_num) P J) (read_nonneg hb hb' J x)

theorem joint_insert (hb : 0 ≤ b) (hb' : b ≤ 3/5) (hi : i ∉ J)
    (hJ : insert i J ⊆ P) (x : Option V) :
    joint b P x J ≤ 5 * joint b P x (insert i J) := by
  have hc := card_le_card hJ
  rw [card_insert_of_notMem hi] at hc
  have eq : weight (1/3) P J = 2 * weight (1/3) P (insert i J) := by
    unfold weight
    rw [card_insert_of_notMem hi, show P.card - J.card = P.card - (J.card + 1) + 1 by omega,
      pow_succ, pow_succ]
    ring
  unfold joint
  rw [eq]
  have h := mul_le_mul_of_nonneg_left (read_insert hb hb' hi x)
    (weight_nonneg (p := (1/3 : ℝ)) (by norm_num) (by norm_num) P (insert i J))
  linarith only [h]

/-- Joint mass of the specified read and inclusion of every requested cell. -/
def mass (b : ℝ) (P : Finset V) (x : Option V) (U : Finset V) : ℝ :=
  ∑ J ∈ P.powerset with U ⊆ J, joint b P x J

theorem mass_nonneg (hb : 0 ≤ b) (hb' : b ≤ 3/5)
    (P : Finset V) (x : Option V) (U : Finset V) : 0 ≤ mass b P x U :=
  sum_nonneg fun J _ => joint_nonneg hb hb' P x J

/-- Pair each set missing i with the set obtained by inserting it. This is
valid even after imposing any other inclusion constraints. -/
theorem mass_insert (hb : 0 ≤ b) (hb' : b ≤ 3/5)
    (hi : i ∈ P) (x : Option V) (U : Finset V) :
    mass b P x U ≤ 6 * mass b P x (insert i U) := by
  let A := P.powerset.filter fun J => U ⊆ J
  let B := A.filter fun J => i ∉ J
  let C := A.filter fun J => i ∈ J
  have hC : C = P.powerset.filter fun J => insert i U ⊆ J := by
    ext J
    simp [C, A, insert_subset_iff, and_assoc, and_left_comm, and_comm]
  have hpair (J) (hJ : J ∈ B) : insert i J ∈ C := by
    obtain ⟨hA, _⟩ := mem_filter.mp hJ
    obtain ⟨hJP, hUJ⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hi (mem_powerset.mp hJP)),
      hUJ.trans (subset_insert _ _)⟩, mem_insert_self _ _⟩
  have hsub : B.image (insert i) ⊆ C := by
    intro K hK
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hK
    exact hpair J hJ
  have hinj : Set.InjOn (insert i) (↑B : Set (Finset V)) :=
    fun _ hs _ ht => insert_erase_invOn.2.injOn (mem_filter.mp hs).2 (mem_filter.mp ht).2
  have hB : (∑ J ∈ B, joint b P x J) ≤ 5 * ∑ J ∈ C, joint b P x J := by
    calc
      _ ≤ ∑ J ∈ B, 5 * joint b P x (insert i J) := by
        refine sum_le_sum fun J hJ => joint_insert hb hb' (mem_filter.mp hJ).2 ?_ x
        exact mem_powerset.mp (mem_filter.mp (mem_filter.mp (hpair J hJ)).1).1
      _ = 5 * ∑ J ∈ B.image (insert i), joint b P x J := by
        rw [sum_image hinj, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
        (fun J _ _ => joint_nonneg hb hb' P x J)) (by norm_num)
  have hsum : (∑ J ∈ C, joint b P x J) + (∑ J ∈ B, joint b P x J) = mass b P x U :=
    sum_filter_add_sum_filter_not A (fun J => i ∈ J) (joint b P x)
  have he : mass b P x (insert i U) = ∑ J ∈ C, joint b P x J := by rw [hC]; rfl
  rw [he]
  linarith only [hsum, hB]

/-- The one-row form of conditional thinning, in joint masses. It holds
without assuming that the read outcome has positive probability. -/
theorem thinning_mass (hb : 0 ≤ b) (hb' : b ≤ 3/5)
    (x : Option V) (hU : U ⊆ P) :
    mass b P x ∅ ≤ 6 ^ U.card * mass b P x U := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, pow_succ, mul_assoc]
    obtain ⟨h1, h2⟩ := insert_subset_iff.mp hU
    exact (ih h2).trans (mul_le_mul_of_nonneg_left
      (mass_insert hb hb' h1 x S) (by positivity))

theorem conditional_thinning (hb : 0 ≤ b) (hb' : b ≤ 3/5)
    (x : Option V) (hU : U ⊆ P) (hx : 0 < mass b P x ∅) :
    (1/8 : ℝ)^U.card ≤ mass b P x U / mass b P x ∅ := by
  have h6 : (1/6 : ℝ)^U.card ≤ mass b P x U / mass b P x ∅ := by
    rw [one_div, inv_pow]
    rw [le_div_iff₀ hx, inv_mul_eq_div, div_le_iff₀ (by positivity), mul_comm]
    exact thinning_mass hb hb' x hU
  exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _) h6

/-- For independent rows conditional on their respective reads, the
exponent is the total number of requested cells. -/
theorem product_thinning {ι : Type} [Fintype ι] (hb : 0 ≤ b) (hb' : b ≤ 3/5)
    (x : ι → Option V) (P U : ι → Finset V) (hU : ∀ i, U i ⊆ P i)
    (hx : ∀ i, 0 < mass b (P i) (x i) ∅) :
    (1/8 : ℝ)^(∑ i, (U i).card) ≤
      ∏ i, mass b (P i) (x i) (U i) / mass b (P i) (x i) ∅ := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => by positivity)
    (fun i _ => conditional_thinning hb hb' (x i) (hU i) (hx i))

omit [DecidableEq V] in
private theorem weights_sum (p : ℝ) (S : Finset V) :
    ∑ A ∈ S.powerset, weight p S A = 1 := by
  unfold weight
  rw [sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

/-- Marginal likelihood of reading no cell for a fixed first mask. -/
theorem inactive_mass (b : ℝ) (P : Finset V) :
    mass b P none ∅ = 1 - b + b * (1 - 1/3)^P.card := by
  have aux (J : Finset V) :
      joint b P none J = weight (1/3) P J * (1-b) +
        (if J = ∅ then b * (1-1/3)^P.card else 0) := by
    by_cases h : J = ∅
    · simp [h, joint, read, weight]
      ring
    · simp [joint, read, h]
  unfold mass
  have he : (P.powerset.filter fun J => (∅ : Finset V) ⊆ J) = P.powerset := by simp
  rw [he]
  simp_rw [aux]
  rw [sum_add_distrib, ← sum_mul, weights_sum, one_mul]
  simp

/-- Integrating over the first mask gives an explicit inactive probability. -/
theorem inactive_average (p b : ℝ) (R : Finset V) :
    (∑ P ∈ R.powerset, weight p R P * mass b P none ∅) =
      1 - b * (1 - (1 - p/3)^R.card) := by
  have aux (P : Finset V) :
      weight p R P * mass b P none ∅ =
        weight p R P * (1-b) +
         b * ((p * (1 - 1/3))^P.card * (1 - p)^(R.card - P.card)) := by
    rw [inactive_mass]
    unfold weight
    rw [mul_pow]
    ring
  simp_rw [aux]
  rw [sum_add_distrib, ← sum_mul, weights_sum, ← mul_sum, sum_pow_mul_eq_add_pow,
    show p * (1 - 1/3) + (1 - p) = 1 - p/3 by ring]
  ring

private theorem miss_four {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (h : 2/3 ≤ n * x) : (1-x)^(n*4) ≤ 1/6 := by
  have hsub : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have h1 : 5/3 ≤ (1+x)^n :=
    le_trans (by linarith only [h]) (one_add_mul_le_pow (by linarith only [hx]) n)
  have h2 : (1+x)^n * (1-x)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg x])
  have h3 : (1-x)^n ≤ 3/5 := by
    linarith only [h2, mul_le_mul_of_nonneg_right h1 (pow_nonneg hsub n)]
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h3 4).trans (by norm_num)

/-- Activation on a nonempty thinned mask for m = 32768, p = 1/4096. -/
def activation : ℝ := 1 / (2 * (1 - (1 - (1/4096 : ℝ)/3)^32768))

theorem miss_bound : (1 - (1/4096 : ℝ)/3)^32768 ≤ 1/6 :=
  miss_four (n := 8192) (by norm_num) (by norm_num) (by norm_num)

private theorem activation_spec {q : ℝ} (h : q ≤ 1/6) :
    0 < 1 / (2 * (1 - q)) ∧ 1 / (2 * (1 - q)) ≤ 3/5 ∧
    1 - (1 / (2 * (1 - q))) * (1 - q) = 1/2 := by
  have hq : 0 < 1 - q := by linarith
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), ?_⟩
  field_simp
  ring

theorem activation_pos : 0 < activation := (activation_spec miss_bound).1

theorem activation_le : activation ≤ 3/5 := (activation_spec miss_bound).2.1

/-- The row is inactive with probability exactly 1/2 before conditioning. -/
theorem fair_owner (R : Finset V) (hR : R.card = 32768) :
    (∑ P ∈ R.powerset, weight (1/4096) R P * mass activation P none ∅) = 1/2 := by
  rw [inactive_average, hR]
  exact (activation_spec miss_bound).2.2

/-- The no-read outcome is always possible. The active outcome is possible
whenever the read cell belongs to the first mask. -/
theorem possible (P : Finset V) (x : Option V) (hx : ∀ i, x = some i → i ∈ P) :
    0 < mass activation P x ∅ := by
  have aux (J : Finset V) (hJ : J ⊆ P) (hpos : 0 < read activation J x) :
      0 < mass activation P x ∅ := by
    have hw : 0 < weight (1/3) P J := by
      unfold weight
      apply mul_pos
      · positivity
      · exact pow_pos (by norm_num) _
    exact (mul_pos hw hpos).trans_le (single_le_sum (f := joint activation P x)
      (fun J _ => joint_nonneg activation_pos.le activation_le P x J)
      (mem_filter.mpr ⟨mem_powerset.mpr hJ, empty_subset _⟩))
  cases x with
  | none => exact aux ∅ (empty_subset _) (by simp [read])
  | some i =>
    exact aux {i} (singleton_subset_iff.mpr (hx i rfl)) (by simpa [read] using activation_pos)

/-- Equation (3), in a single row at the parameters of the crossed gadget.
The requested cells may even include the read cell. -/
theorem row_bound (x : Option V) (hU : U ⊆ P) (hx : ∀ i, x = some i → i ∈ P) :
    (1/8 : ℝ)^U.card ≤ mass activation P x U / mass activation P x ∅ :=
  conditional_thinning activation_pos.le activation_le x hU (possible P x hx)

end
end PCAll.Thinning
