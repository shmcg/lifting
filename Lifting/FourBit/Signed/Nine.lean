module

public import Lifting.FourBit.Signed.Selector
public import Lifting.FourBit.Signed.TwoTests

/-!
# Two moments for the selector on nine addresses

To use the normalization on square arrays, pad each letter by an unused copy
of the other player's alphabet. The active selector has nine orthogonal
projections of equal size. Their normalization gives gain three.
-/

@[expose] public section

noncomputable section

namespace FourBit.Signed

open Finset
open scoped BigOperators

variable {n : ℕ}

namespace Nine

private abbrev A := (Fin 9 → Bool) × (Fin 9 × Bool)
private abbrev W (n : ℕ) := Fin n → A
private abbrev I := Option (Fin 9)

private def signBit (b : Bool) : ℝ := if b then 1 else -1

private def left : I → A → ℝ
  | none, _ => 1
  | some i, a => signBit (a.1 i)

private def right : I → A → ℝ
  | none, _ => 1
  | some i, a => if a.2.1 = i then 3 * signBit a.2.2 else 0

private def flip (i : Fin 9) (a : A) : A :=
  (fun j => if j = i then !a.1 j else a.1 j, a.2)

private lemma flip_cancel (i : Fin 9) (f : A → ℝ) (h : ∀ a, f (flip i a) = -f a) :
    (𝔼 a, f a) = 0 := by
  have hi : Function.Involutive (flip i) := by
    intro a
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases e : j = i <;> simp [flip, e]
  have he := Fintype.expect_equiv (hi.toPerm _) (fun a => -f a) f (fun a => (h a).symm)
  rw [expect_neg_distrib] at he
  linarith

private lemma left_ortho (i j : I) :
    (𝔼 a, left i a * left j a) = if i = j then 1 else 0 := by
  cases i with
  | none =>
    cases j with
    | none => simp [left]
    | some j =>
      rw [ite_eq_right (by simp)]
      apply flip_cancel j
      intro a
      cases e : a.1 j <;> simp [left, signBit, flip, e]
  | some i =>
    cases j with
    | none =>
      rw [ite_eq_right (by simp)]
      apply flip_cancel i
      intro a
      cases e : a.1 i <;> simp [left, signBit, flip, e]
    | some j =>
      by_cases h : j = i
      · subst j
        have he (a : A) : left (some i) a * left (some i) a = 1 := by
          cases e : a.1 i <;> simp [left, signBit, e]
        simp [he]
      rw [ite_eq_right (by simpa using Ne.symm h)]
      apply flip_cancel i
      intro a
      cases e : a.1 i <;> cases ee : a.1 j <;> simp [left, signBit, flip, h, e, ee]

private lemma right_ortho (i j : I) :
    (𝔼 a, right i a * right j a) = if i = j then 1 else 0 := by
  rw [← univ_product_univ, expect_product]
  cases i <;> cases j
  · simp [right]
  all_goals
    simp only [right, Fintype.expect_const]
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, signBit, ite_true, Bool.false_eq_true, ite_false,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    simp [ite_mul, mul_ite, sum_add_distrib]
  split_ifs <;> norm_num <;> grind

private def project (U : I → A → ℝ) (f : A → ℝ) (i : I) :=
  𝔼 a, f a * U i a

private lemma bessel (U : I → A → ℝ)
    (ho : ∀ i j, (𝔼 a, U i a * U j a) = if i = j then 1 else 0)
    (f : A → ℝ) :
    ∑ i, (project U f i)^2 ≤ 𝔼 a, (f a)^2 := by
  let c := project U f
  let g := fun a => ∑ i, c i * U i a
  have hg (j : I) : (𝔼 a, g a * U j a) = c j := by
    simp only [g, sum_mul, mul_assoc, expect_sum_comm, ← mul_expect, ho]
    simp [mul_ite]
  have hc (u : A → ℝ) (h : ∀ j, (𝔼 a, u a * U j a) = c j) :
      (𝔼 a, u a * g a) = ∑ i, (c i)^2 := by
    simp only [g, mul_sum, mul_left_comm (u _) (c _), expect_sum_comm, ← mul_expect, h, sq]
  have hv : 0 ≤ 𝔼 a, (f a - g a)^2 := expect_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, mul_assoc, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    hc f (fun _ => rfl), show (𝔼 a, g a ^ 2) = ∑ i, (c i)^2 by simpa only [sq] using hc g hg] at hv
  change ∑ i, (c i)^2 ≤ _
  linarith

private def atom (t : Bool) (a b : A) : ℝ :=
  if t then 3 * signBit (sel a.1 b.2) else 1

private lemma atom_eq (a b : A) :
    atom true a b = ∑ i : Fin 9, left (some i) a * right (some i) b := by
  simp [left, right, mul_ite]
  cases e : a.1 b.2.1 <;> cases e' : b.2.2 <;> simp [atom, signBit, sel, e, e']

private def localCoeff (t : Bool) (u v : A → ℝ) : ℝ :=
  𝔼 a, 𝔼 b, u a * v b * atom t a b

private lemma free (u v : A → ℝ) :
    localCoeff false u v = project left u none * project right v none := by
  simp only [project, localCoeff, atom, left, right, Bool.false_eq_true, ite_false, mul_one,
    expect_mul_expect]

private lemma active (u v : A → ℝ) :
    localCoeff true u v = ∑ i : Fin 9, project left u (some i) * project right v (some i) := by
  simp only [localCoeff, atom_eq, mul_sum, expect_sum_comm, project, expect_mul_expect,
    mul_mul_mul_comm (u _) (v _)]

private def energy9 (u : W n → ℝ) : ℝ := 𝔼 x, (u x)^2

private def coeff9 (s : Mask n) (M : W n → W n → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, M x y * ∏ i, atom (s i) (x i) (y i)

private def headAt (u : W (n+1) → ℝ) (x : W n) (a : A) : ℝ :=
  u (Fin.cons a x)

private def proj (U : I → A → ℝ) (u : W (n+1) → ℝ) (i : I) (x : W n) : ℝ :=
  project U (headAt u x) i

private lemma mean_cons (f : W (n+1) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : W n, 𝔼 a, f (Fin.cons a x) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => A) _ _ (fun _ => rfl)).symm

private lemma energy_step (U : I → A → ℝ) (u : W (n+1) → ℝ)
    (ho : ∀ i j, (𝔼 a, U i a * U j a) = if i = j then 1 else 0) :
    ∑ i, energy9 (proj U u i) ≤ energy9 u := by
  unfold energy9
  rw [← expect_sum_comm, mean_cons (n := n)]
  exact expect_le_expect fun x _ => bessel U ho (headAt u x)

private def outer9 (u v : W n → ℝ) (x y : W n) := u x * v y

private lemma step (u v : W (n+1) → ℝ) (t : Bool) (s : Mask n) :
    coeff9 (Fin.cons t s) (outer9 u v) =
      coeff9 s (fun x y => localCoeff t (headAt u x) (headAt v y)) := by
  unfold coeff9
  rw [mean_cons (n := n)]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mean_cons (n := n)]
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  simp only [localCoeff, expect_mul, outer9, headAt, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_assoc]

private def cost (M : W n → W n → ℝ) : ℝ := ∑ s, |coeff9 s M|

private lemma branch (u v : W (n+1) → ℝ) :
    cost (outer9 u v) ≤
      ∑ i, cost (outer9 (proj left u i) (proj right v i)) := by
  unfold cost
  rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp
    (fun s => |coeff9 s (outer9 u v)|), Fintype.sum_prod_type, Fintype.sum_bool]
  conv_rhs => rw [sum_comm]
  rw [add_comm, ← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  change |coeff9 (Fin.cons false s) (outer9 u v)| + |coeff9 (Fin.cons true s) (outer9 u v)| ≤ _
  rw [step, step, Fintype.sum_option]
  simp only [free, active, coeff9, sum_mul, expect_sum_comm, outer9, proj]
  exact add_le_add le_rfl (abs_sum_le_sum_abs _ _)

private lemma energy_nonneg (u : W n → ℝ) : 0 ≤ energy9 u :=
  expect_nonneg fun _ _ => sq_nonneg _

private theorem rankOne (u v : W n → ℝ) :
    cost (outer9 u v) ≤ √(energy9 u) * √(energy9 v) := by
  induction n with
  | zero =>
    simp [cost, coeff9, outer9, energy9, Real.sqrt_sq_eq_abs, abs_mul]
  | succ n ih =>
    apply (branch u v).trans
    apply (sum_le_sum fun i _ => ih _ _).trans
    apply (Real.sum_sqrt_mul_sqrt_le univ (fun i => energy_nonneg (proj left u i))
      (fun i => energy_nonneg (proj right v i))).trans
    exact mul_le_mul (Real.sqrt_le_sqrt (energy_step left u left_ortho))
      (Real.sqrt_le_sqrt (energy_step right v right_ortho))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

variable {ι : Type} [Fintype ι]

/-- The conclusion holds for every finite real factorization, without positivity. -/
private theorem recovery (M : W n → W n → ℝ) (A B : ι → W n → ℝ)
    (h : ∀ x y, M x y = ∑ i, A i x * B i y) :
    cost M ≤ ∑ i, √(energy9 (A i)) * √(energy9 (B i)) := by
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => rankOne (A i) (B i)))
  unfold cost
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  simp only [coeff9, h, sum_mul, expect_sum_comm, outer9]
  exact abs_sum_le_sum_abs _ _

private lemma unit_energy (A : ι → W n → ℝ) (h : ∀ x, ∑ i, (A i x)^2 ≤ 1) :
    ∑ i, energy9 (A i) ≤ 1 := by
  unfold energy9
  rw [← expect_sum_comm]
  exact (expect_le_expect (g := fun _ => (1 : ℝ)) fun x _ => h x).trans_eq
    (Fintype.expect_const _)

/-- All entrywise powers of a single unit-ball factorization have cost at most one. -/
private theorem moments (M : W n → W n → ℝ) (A B : ι → W n → ℝ)
    (h : ∀ x y, M x y = ∑ i, A i x * B i y)
    (ha : ∀ x, ∑ i, (A i x)^2 ≤ 1) (hb : ∀ y, ∑ i, (B i y)^2 ≤ 1) (k : ℕ) :
    cost (fun x y => M x y ^ k) ≤ 1 := by
  let lift (U : ι → W n → ℝ) (t : Fin k → ι) (x : W n) := ∏ j, U (t j) x
  have hpow (x y : W n) :
      M x y ^ k = ∑ t, lift A t x * lift B t y := by
    simp only [lift, ← prod_mul_distrib, ← Fintype.prod_sum (fun _ : Fin k => fun i => A i x * B i y),
      prod_const, card_univ, Fintype.card_fin, h]
  have hunit (U : ι → W n → ℝ) (hu : ∀ x, ∑ i, (U i x)^2 ≤ 1) (x : W n) :
      ∑ t, (lift U t x)^2 ≤ 1 := by
    simp only [lift, ← prod_pow, ← Fintype.prod_sum (fun _ : Fin k => fun i => (U i x)^2),
      prod_const, card_univ, Fintype.card_fin]
    exact pow_le_one₀ (sum_nonneg fun _ _ => sq_nonneg _) (hu x)
  apply (recovery _ _ _ hpow).trans
  apply (Real.sum_sqrt_mul_sqrt_le univ
    (fun t => energy_nonneg (lift A t)) (fun t => energy_nonneg (lift B t))).trans
  simpa using mul_le_mul (Real.sqrt_le_sqrt (unit_energy (lift A) (hunit A ha)))
    (Real.sqrt_le_sqrt (unit_energy (lift B) (hunit B hb)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private def output (x y : W n) : Mask n :=
  selWord (fun i => (x i).1) (fun i => (y i).2)

private def recover9 (M : W n → W n → ℝ) (z : Mask n) : ℝ :=
  𝔼 x, 𝔼 y, if z = output x y then (Fintype.card (Mask n) : ℝ) * M x y else 0

private lemma push (M : W n → W n → ℝ) (g : Mask n → ℝ) :
    (𝔼 z, recover9 M z * g z) = 𝔼 x, 𝔼 y, M x y * g (output x y) := by
  unfold recover9
  simp_rw [expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun y _ => ?_
  rw [Fintype.expect_eq_sum_div_card]
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  field_simp

private lemma cost_eq (M : W n → W n → ℝ) :
    weightedMass 3 (recover9 M) = cost M := by
  refine sum_congr rfl fun s _ => ?_
  have hh (x y : W n) :
      (∏ i, atom (s i) (x i) (y i)) =
        (3 : ℝ) ^ weight s * character s (output x y) := by
    unfold weight character
    rw [← prod_const, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases h : s i <;> simp only [atom, signBit, output, selWord, Bool.false_eq_true,
      ite_true, ite_false, mul_one]
    rfl
  have he : coeff9 s M = (3 : ℝ) ^ weight s * fourier (recover9 M) s := by
    unfold coeff9 fourier
    rw [push]
    simp only [hh, mul_expect, mul_left_comm (M _ _) ((3 : ℝ) ^ weight s)]
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ weight s)]

private theorem framePair [Nonempty ι] (f : Mask n → ℝ)
    (hf : ∀ z, f z ≠ 0 → f z = 1 ∨ f z = -1)
    (U : Frame (W n) ι)
    (h : ∀ x y, f (output x y) ≠ 0 → 0 < f (output x y) * score U x y) :
    ∃ P Q : Mask n → ℝ, weightedMass 3 P ≤ 1 ∧ weightedMass 3 Q ≤ 1 ∧
      (1 ≤ (Fintype.card ι : ℝ) * 𝔼 z, Q z) ∧
      (∀ z, 0 ≤ Q z) ∧ ∀ z, f z ≠ 0 → Q z ≤ f z * P z := by
  obtain ⟨V, hv, hs, hb, ht⟩ := balancedFrame U
  have he (k : ℕ) : weightedMass 3 (recover9 (fun x y => (score V x y)^k)) ≤ 1 := by
    rw [cost_eq]
    refine moments _ (fun i x => V.1 x i) (fun i y => V.2 y i) (fun _ _ => rfl) ?_ ?_ k
    · intro x
      simpa only [sq, dotProduct] using (hv.1 x).le
    · intro y
      simpa only [sq, dotProduct] using (hv.2 y).le
  refine ⟨recover9 (score V), recover9 (fun x y => (score V x y)^2),
    by simpa using he 1, he 2, ?_, ?_, ?_⟩
  · have hmean := push (fun x y => (score V x y)^2) (fun _ => 1)
    simp only [mul_one] at hmean
    rwa [hmean]
  · intro z
    refine expect_nonneg fun _ _ => expect_nonneg fun _ _ => ?_
    split <;> positivity
  intro z hz
  unfold recover9
  simp only [mul_expect]
  refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
  by_cases heq : z = output x y
  · subst z
    simp only [ite_true]
    rw [mul_left_comm (f _)]
    exact mul_le_mul_of_nonneg_left
      (compare_sign (hf _ hz) (h x y hz) (hs x y (right_ne_zero_of_mul (h x y hz).ne'))
        (hb x y)) (by positivity)
  simp [heq]

end Nine

open Nine

/-- Every matrix strictly realizing a nonempty partial sign function lifted
by a nine-address selector yields two functions of weighted mass at most one.
The gain is three in each active coordinate. -/
theorem ninePair (f : Mask n → ℝ) (hf : ∀ z, f z ≠ 0 → f z = 1 ∨ f z = -1)
    (hne : ∃ z, f z ≠ 0) (M : Matrix (Fin n → Fin 9 → Bool) (Fin n → Fin 9 × Bool) ℝ)
    (h : ∀ x y, f (selWord x y) ≠ 0 → 0 < f (selWord x y) * M x y) :
    ∃ P Q : Mask n → ℝ, weightedMass 3 P ≤ 1 ∧ weightedMass 3 Q ≤ 1 ∧
      (1 ≤ (M.rank : ℝ) * 𝔼 z, Q z) ∧
      (∀ z, 0 ≤ Q z) ∧ ∀ z, f z ≠ 0 → Q z ≤ f z * P z := by
  obtain ⟨z,hz⟩ := hne
  let x : Fin n → Fin 9 → Bool := fun i _ => z i
  let y : Fin n → Fin 9 × Bool := fun _ => (0,true)
  have he : selWord x y = z := by
    funext i
    simp [selWord, sel, x, y]
  have hm : M ≠ 0 := by
    intro hzero
    have h' := h x y (he.symm ▸ hz)
    simp [hzero] at h'
  obtain ⟨L,R,hLR⟩ := rank_decompose M
  have hn : Nonempty (Fin M.rank) := by
    by_contra hn
    have : IsEmpty (Fin M.rank) := not_nonempty_iff.mp hn
    apply hm
    ext a b
    simp only [hLR, univ_eq_empty, sum_empty, Matrix.zero_apply]
  let U : Frame (W n) (Fin M.rank) :=
    (fun a j => L j (fun i => (a i).1), fun b j => R j (fun i => (b i).2))
  have hs (a b : W n) (h0 : f (output a b) ≠ 0) :
      0 < f (output a b) * score U a b := by
    have h' := h (fun i => (a i).1) (fun i => (b i).2) h0
    rw [hLR] at h'
    exact h'
  simpa only [Fintype.card_fin] using framePair f hf U hs

end FourBit.Signed
