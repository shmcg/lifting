module

public import Lifting.PHCC.ListLower
public import Lifting.PHCC.ProbRank

@[expose] public section

/-!
# Amplification by a fixed multiple of the error exponent

For k large we use the existing pointwise accuracy: the scaled error 3ε
is squared by one ternary majority. For bounded k the constant-error
amplifier suffices. Neither case incurs a factor depending on k in log rank.
-/

namespace PHCC
open Finset

/-- Uniform finite-seed probabilistic rank at pointwise error
min(1/3, 2^(-k)), with the rank bounded for every seed. -/
def PRankAt {X Y : Type} [Fintype X] [Fintype Y] (p : ℕ) [Fact p.Prime]
    (r k : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
    (∀ w, (P w).rank ≤ 2^r) ∧ ∀ x y,
      max 3 (2^k) * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω

/-- The rank overhead depends only on the multiplier of the error exponent. -/
def rankBoostCost (D : ℕ) : ℕ := 108*(3*D+1)^2

namespace PRankAt
variable {p r k : ℕ} [Fact p.Prime] {X Y : Type} [Fintype X] [Fintype Y]
  {f : X → Y → Bool}

/-- In each round, triple the rank budget (with three bits of slack)
and double the accuracy exponent of the scaled error. -/
private theorem iter (h : PRankAt p r k f) (hk : 2 ≤ k) (t : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
      (∀ w, (P w).rank ≤ 2^(3^t*(r+3)-3)) ∧ ∀ x y,
        3 * 2^(2^t*(k-2)) * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1)
          ≤ Fintype.card Ω := by
  induction t with
  | zero =>
    obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
    refine ⟨Ω,hΩ,hne,P,?_,?_⟩
    · simpa using hP
    intro x y
    rw [pow_zero,one_mul]
    refine (Nat.mul_le_mul_right _ ?_).trans (he x y)
    apply le_trans _ (le_max_right _ _)
    calc
      3 * 2^(k-2) ≤ 2^2 * 2^(k-2) := Nat.mul_le_mul_right _ (by decide)
      _ = 2^k := by rw [← pow_add, Nat.add_sub_of_le hk]
  | succ t ih =>
    obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := ih
    let Q (w : Ω × Ω × Ω) : Matrix X Y (ZMod p) :=
      Matrix.of fun x y => maj3 (P w.1 x y) (P w.2.1 x y) (P w.2.2 x y)
    refine ⟨_,inferInstance,inferInstance,Q,?_,?_⟩
    · intro w
      refine (rank_maj3 _ _ _ _ (Nat.one_le_pow _ _ (by decide))
        (hP w.1) (hP w.2.1) (hP w.2.2)).trans ?_
      have ht : 3 ≤ 3^t*(r+3) :=
        le_trans (by omega : 3 ≤ r+3) (Nat.le_mul_of_pos_left _ (by positivity))
      rw [← Nat.pow_mul, show 4 = (2:ℕ)^2 by decide, ← Nat.pow_add, pow_succ' 3, mul_assoc 3 (3^t)]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro x y
      rw [pow_succ' 2, two_mul, add_mul]
      exact double_accuracy (fun w (_ : Unit) => P w x y) (fun _ => f x y)
        () _ (he x y)

private theorem fix_list {a b : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (K : Type) [Field K] [DecidableEq K] [CharP K p]
    (P : Ω → Matrix X Y (ZMod p)) (hP : ∀ w, (P w).rank ≤ 2^b)
    (he : ∀ x y, 2^a * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω) : ListApprox K f a b := by
  intro I _ u v
  let err (w : Ω) (i : I) := if P w (u i) (v i) = ((f (u i) (v i)).toNat : ZMod p)
    then 0 else (1:ℕ)
  have h : (∑ w, 2^a * ∑ i, err w i) ≤ ∑ _ : Ω, Fintype.card I := by
    rw [← mul_sum, sum_comm, mul_sum]
    have hh := sum_le_sum (s := univ) (fun i _ => he (u i) (v i))
    simpa only [err,sum_const,card_univ,smul_eq_mul,mul_comm] using hh
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty h
  let φ := ZMod.castHom (show p ∣ p from dvd_refl _) K
  refine ⟨_,(rk_field_map φ (P w)).trans (hP w),?_⟩
  refine (Nat.mul_le_mul_left _ (sum_le_sum ?_)).trans hw
  intro i _
  by_cases hi : P w (u i) (v i) = ((f (u i) (v i)).toNat : ZMod p)
  · simp [err,hi]
  · simp only [err,hi,ite_false]
    split <;> omega

/-- Amplify the error exponent by an arbitrary factor D, then fix a seed
for any finite list of entries and extend scalars to the target field. -/
theorem toListApprox (h : PRankAt p r k f) (K : Type) [Field K] [DecidableEq K]
    [CharP K p] (D : ℕ) : ListApprox K f (D*k) (rankBoostCost D * (r+3)) := by
  by_cases hk : k ≤ 3
  · obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
    intro u v
    obtain ⟨A,hA,ha⟩ := rank_sim K p (f:=f) P hP (fun x y =>
      (Nat.mul_le_mul_right _ (le_max_left _ _)).trans (he x y)) (D*k) u v
    refine ⟨A,hA.trans (Nat.pow_le_pow_right (by decide) ?_),ha⟩
    unfold rankBoostCost
    have hdk : D*k ≤ 3*D := by rw [mul_comm D]; exact Nat.mul_le_mul_right _ hk
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  let t := (Nat.log 2 (3*D+1)).succ
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h.iter (by omega) t
  have ht : 3*D+1 < 2^t := Nat.lt_pow_succ_log_self (by decide) _
  have ha : D*k ≤ 2^t*(k-2) := by
    calc
      D*k ≤ D*(2*(k-2)) := Nat.mul_le_mul_left D (by omega)
      _ = (2*D)*(k-2) := by ring
      _ ≤ 2^t*(k-2) := Nat.mul_le_mul_right _ (by omega)
  have hb : 3^t ≤ rankBoostCost D := by
    have ht' : 2^t ≤ 2*(3*D+1) := by
      unfold t
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
    refine (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) t).trans ?_
    rw [← pow_mul, mul_comm 2 t, pow_mul]
    refine (Nat.pow_le_pow_left ht' _).trans ?_
    unfold rankBoostCost
    nlinarith
  refine fix_list K P (fun w => (hP w).trans (Nat.pow_le_pow_right (by decide) ?_)) ?_
  · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hb)
  · intro x y
    refine (Nat.mul_le_mul_right _ ?_).trans (he x y)
    exact (Nat.pow_le_pow_right (by decide) ha).trans (Nat.le_mul_of_pos_left _ (by decide))

/-- One common orientation works for every legal padding and every
choice of input list. The rank cost is independent of the padding. -/
theorem padded {m n s : ℕ} {g : X → Y → Bool} {F : ℕ → Bool}
    (h : PRankAt p r k (Lift g F n))
    (K : Type) [Field K] [DecidableEq K] [CharP K p]
    (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hm : 2*m ≤ n) (D : ℕ) :
    ∃ e : Bool, ∀ j, m ≤ j → j ≤ n-2*m →
      ListApprox K (fun x y : Bits m => orient F n e (j+s*bitOverlap x y))
        (D*k) (rankBoostCost D * (r+3)) := by
  obtain ⟨t,e,ht,he,hpad⟩ := gadget_padded_reduction g hg
  have hts : t = s := by have := he.trans hx.symm; omega
  subst t
  refine ⟨e,?_⟩
  intro j hj hj' I _ u v
  obtain ⟨A,B,hab⟩ := hpad m n j hj (by omega)
  obtain ⟨M,hM,herr⟩ := h.toListApprox K D (fun i => A (u i)) (fun i => B (v i))
  refine ⟨M.submatrix A B,(M.rank_submatrix_le A B).trans hM,?_⟩
  have hval (x y : Bits m) :
      orient F n e (j+s*bitOverlap x y) = Lift g F n (A x) (B y) := by
    rw [← hab x y,lift_flipped]
  simpa only [Matrix.submatrix_apply,hval] using herr

end PRankAt

end PHCC

/-!
# The rigidity scale for variable accuracy

Use a window of length m = Z² k. With H = k the square root in the price
bound is exactly Zk, so the rank threshold and error exponents are integers.
-/

namespace PHCC

/-- The error allowance includes a union bound over three error sources. -/
theorem sharp_rigid {K : Type} [Field K] {m Z k : ℕ}
    (hm : m = Z^2*k) (hZ : 64 ≤ Z) (hk : 1 ≤ k)
    {c : K} {P} (hp : PriceRules (m:ℝ) (kernelMat m c) P)
    (A : Matrix (Bits m) (Bits m) K)
    (he : 2^(64*k) * supportCount (kernelMat m c - A) ≤ 3*2^(2*m)) :
    2^(Z*k) < A.rank := by
  have hs : 64*k ≤ m := by
    rw [hm]
    exact Nat.mul_le_mul_right _ (hZ.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have hs' : 32*k ≤ 2*m := by omega
  have he' : supportCount (kernelMat m c - A) ≤ 2^(2*m-32*k) := by
    apply Nat.le_of_mul_le_mul_left (c := 2^(64*k)) _ (by positivity)
    refine he.trans ?_
    calc
      _ ≤ 2^(32*k) * 2^(2*m) :=
        Nat.mul_le_mul_right _ ((by decide : 3 ≤ 2^2).trans
          (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = _ := by
        rw [← pow_add, ← pow_add, show 32*k+2*m = 64*k+(2*m-32*k) by omega]
  have hrange : (k:ℝ) ≤ (m:ℝ)/64 := by
    have h64 : (64:ℝ)*k ≤ m := by exact_mod_cast hs
    linarith
  have hcast : 2*(m:ℝ) - 32*(k:ℝ) = ((2*m-32*k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs']
    push_cast
    rfl
  have hsq : (m:ℝ)*k = ((↑(Z*k) : ℝ))^2 := by
    rw [hm]
    push_cast
    ring
  have h := price_rigidity hp (H := (k:ℝ)) (by exact_mod_cast hk) hrange A
  rw [hcast, Real.rpow_natCast, hsq, Real.sqrt_sq (by positivity), Real.rpow_natCast] at h
  have hrank := h (by exact_mod_cast he')
  exact_mod_cast hrank

/-- Rounding up in units of k adds at most k to the exponent.
The constant C depends only on the minimum scale and amplification cost. -/
theorem choose_scale (Z₀ L : ℕ) : ∃ C : ℕ, ∀ r k : ℕ, 1 ≤ k → ∃ Z : ℕ,
    Z₀ ≤ Z ∧ 8*(rankBoostCost (64+L)*(r+3)) ≤ Z*k ∧ Z*k ≤ C*(r+k) := by
  let D := rankBoostCost (64+L)
  refine ⟨Z₀+1+24*D, ?_⟩
  intro r k hk
  let A := 8*(D*(r+3))
  refine ⟨Z₀ + (A/k + 1), Nat.le_add_right _ _, ?_, ?_⟩
  · have h := Nat.lt_mul_div_succ A hk
    rw [Nat.mul_comm] at h
    exact h.le.trans (Nat.mul_le_mul_right _ (by omega))
  · calc
      _ = (Z₀+1)*k + (A/k)*k := by ring
      _ ≤ (Z₀+1)*(r+k) + A :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.div_mul_le_self _ _)
      _ ≤ (Z₀+1)*(r+k) + 24*D*(r+k) := by
        apply Nat.add_le_add_left
        calc
          A = (8*D)*(r+3) := by unfold A; ring
          _ ≤ (8*D)*(3*(r+k)) := Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
      _ = _ := by rw [Nat.add_mul (Z₀+1) (24*D)]

end PHCC
