module

public import Lifting.Collision.Growth
public import Lifting.Collision.Model
public import Lifting.Collision.Conical
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # An exponential lower bound for structured Schur states

A linear functional on matrices takes no larger a value on a bounded
nonnegative outer product than on some rectangle in its support.
We apply this separately to each diagonal entry. -/

@[expose] public section

namespace Collision
noncomputable section
open Finset

section Rounding

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- Maximize a linear functional on the support face of a box. -/
private theorem box_round (D : (X → ℝ) →ₗ[ℝ] ℝ) (f : X → ℝ) {r : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ r) :
    ∃ A : Finset X, (∀ i ∈ A, 0 < f i) ∧
      D f ≤ D (fun i => if i ∈ A then r else 0) := by
  let e (i j : X) : ℝ := if i = j then 1 else 0
  have h (g : X → ℝ) : D g = ∑ i, g i * D (e i) := by
    have hsum : g = ∑ i, g i • e i := by
      funext j
      simp [e, Finset.sum_apply, mul_ite]
    calc
      _ = D (∑ i, g i • e i) := congrArg D hsum
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  let A := univ.filter fun i => 0 < f i ∧ 0 < D (e i)
  refine ⟨A, fun i hi => (mem_filter.mp hi).2.1, ?_⟩
  rw [h, h (fun i => if i ∈ A then r else 0)]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi]
    exact mul_le_mul_of_nonneg_right (hb i) (mem_filter.mp hi).2.2.le
  · rw [ite_eq_right hi, zero_mul]
    rcases (hf i).eq_or_lt with he | hp
    · simp [← he]
    · exact mul_nonpos_of_nonneg_of_nonpos (hf i) (le_of_not_gt fun hpos =>
        hi (mem_filter.mpr ⟨mem_univ i, hp, hpos⟩))


omit [Fintype Y] [DecidableEq X] [DecidableEq Y] in
private theorem normalize_prod [Nonempty X] (f : X → ℝ) (g : Y → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) (hb : ∀ x y, f x * g y ≤ 1) :
    ∃ (u : X → ℝ) (v : Y → ℝ), (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ y, 0 ≤ v y ∧ v y ≤ 1) ∧ ∀ x y, f x * g y = u x * v y := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ f univ_nonempty
  rcases (hf a).eq_or_lt with h | h
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ => ⟨le_rfl, zero_le_one⟩, fun x _ => ?_⟩
    rw [le_antisymm ((ha x (mem_univ _)).trans h.ge) (hf x), zero_mul, zero_mul]
  refine ⟨fun x => f x / f a, fun y => f a * g y, fun x =>
    ⟨div_nonneg (hf x) h.le, (div_le_one h).mpr (ha x (mem_univ _))⟩,
    fun y => ⟨mul_nonneg h.le (hg y), hb a y⟩, fun x y => ?_⟩
  rw [← mul_assoc, div_mul_cancel₀ _ h.ne']

private def rowMap (g : Y → ℝ) : (X → ℝ) →ₗ[ℝ] (X → Y → ℝ) where
  toFun f x y := f x * g y
  map_add' _ _ := by funext x y; exact add_mul _ _ _
  map_smul' _ _ := by funext x y; exact mul_assoc _ _ _

private def colMap (f : X → ℝ) : (Y → ℝ) →ₗ[ℝ] (X → Y → ℝ) where
  toFun g x y := f x * g y
  map_add' _ _ := by funext x y; exact mul_add _ _ _
  map_smul' _ _ := by funext x y; exact mul_left_comm _ _ _


private theorem product_round (L : (X → Y → ℝ) →ₗ[ℝ] ℝ)
    (f : X → ℝ) (g : Y → ℝ) {r s : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hfr : ∀ x, f x ≤ r) (hgs : ∀ y, g y ≤ s) :
    ∃ (A : Finset X) (B : Finset Y), (∀ x ∈ A, 0 < f x) ∧
      (∀ y ∈ B, 0 < g y) ∧ L (fun x y => f x * g y) ≤ (r * s) * L (rect A B) := by
  obtain ⟨A, ha, hra⟩ := box_round (L.comp (rowMap g)) f hf hfr
  obtain ⟨B, hb, hrb⟩ := box_round (L.comp (colMap fun x => if x ∈ A then r else 0)) g hg hgs
  refine ⟨A, B, ha, hb, hra.trans (hrb.trans ?_)⟩
  have h : (fun x y => (if x ∈ A then r else 0) * (if y ∈ B then s else 0)) =
      (r * s) • rect A B := by
    funext x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [rect, hx, hy]
  change L (fun x y => (if x ∈ A then r else 0) * (if y ∈ B then s else 0)) ≤ _
  rw [h, map_smul, smul_eq_mul]


private theorem cut_bounds {a t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a ∧ a ≤ 1) :
    let b := if t < a then a else 0
    (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ a-b ∧ a-b ≤ t) ∧ (0 < b → t < a) := by
  dsimp
  split
  · rename_i h
    exact ⟨ha, by simpa using ht, fun _ => h⟩
  · rename_i h
    simp [ha.1, not_lt.mp h]

/-- Rounding with a margin. No assumption of global positivity on L is used. -/
theorem margin_round [Nonempty X] (L : (X → Y → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ A B, |L (rect A B)| ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (f : X → ℝ) (g : Y → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (hb : ∀ x y, f x * g y ≤ 1) :
    ∃ (A : Finset X) (B : Finset Y),
      (∀ x ∈ A, ∀ y ∈ B, t^2 < f x * g y) ∧
      L (fun x y => f x * g y) ≤ L (rect A B) + 2*t := by
  obtain ⟨u, v, hu, hv, huv⟩ := normalize_prod f g hf hg hb
  let a x := if t < u x then u x else 0
  let b y := if t < v y then v y else 0
  have ha x := cut_bounds ht (hu x)
  have hb' y := cut_bounds ht (hv y)
  obtain ⟨A, B, ax, by', h0⟩ := product_round L a b
    (fun x => (ha x).1.1) (fun y => (hb' y).1.1)
    (fun x => (ha x).1.2) (fun y => (hb' y).1.2)
  obtain ⟨S, T, _, _, h1⟩ := product_round L (fun x => u x - a x) v
    (fun x => (ha x).2.1.1) (fun y => (hv y).1)
    (fun x => (ha x).2.1.2) (fun y => (hv y).2)
  obtain ⟨P, Q, _, _, h2⟩ := product_round L a (fun y => v y - b y)
    (fun x => (ha x).1.1) (fun y => (hb' y).2.1.1)
    (fun x => (ha x).1.2) (fun y => (hb' y).2.1.2)
  refine ⟨A, B, ?_, ?_⟩
  · intro x hx y hy
    rw [huv, sq]
    have hu' := (ha x).2.2 (ax x hx)
    have hv' := (hb' y).2.2 (by' y hy)
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hu'.le hv' ht (lt_of_le_of_lt ht hu')
  have e : (fun x y => f x * g y) = (fun x y => a x * b y) +
      (fun x y => (u x - a x) * v y) + (fun x y => a x * (v y - b y)) := by
    funext x y
    simp only [huv, Pi.add_apply]
    ring
  rw [e, map_add, map_add]
  rw [one_mul, one_mul] at h0
  rw [mul_one] at h1
  rw [one_mul] at h2
  have s1 := h1.trans (mul_le_of_le_one_right ht (le_of_abs_le (hL S T)))
  have s2 := h2.trans (mul_le_of_le_one_right ht (le_of_abs_le (hL P Q)))
  linarith

end Rounding


section Structure

/-- Real square matrices on a fixed coordinate set. -/
abbrev StateSpace (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- The Schur states' cyclic overlap, in the given order. -/
def cyclic {k d : ℕ} (M : Fin k → StateSpace d) : ℝ :=
  (List.ofFn M).prod.trace

/-- A robust structured representation. Every tuple has one fixed ordering
and a fixed label that must be valid whenever its overlap exceeds ε. This
includes the convention of using increasing order for each unordered set. -/
def HasStates {X Y Z : Type} (k d : ℕ) (ε : ℝ) (R : X → Y → Z → Prop) : Prop :=
  let P := Fin ((k-1)*d+1)
  0 < d ∧ ∃ (A : P → X → StateSpace d) (B : P → Y → StateSpace d),
    (∀ i x, (A i x).PosSemidef ∧ ∀ h j, 0 ≤ A i x h j) ∧
    (∀ i y, (B i y).PosSemidef ∧ ∀ h j, 0 ≤ B i y h j) ∧
    (∀ i x y, ((A i x).hadamard (B i y)).trace = 1) ∧
    ∀ e : Fin k → P, Function.Injective e →
      ∃ (π : Equiv.Perm (Fin k)) (w : Z), ∀ x y,
        ε < cyclic (fun j => (A (e (π j)) x).hadamard (B (e (π j)) y)) → R x y w

theorem HasStates.mono {X Y Z : Type} {k d : ℕ} {ε ε' : ℝ} {R : X → Y → Z → Prop}
    (h : HasStates k d ε R) (he : ε ≤ ε') : HasStates k d ε' R := by
  obtain ⟨hd, A, B, ha, hb, ht, hr⟩ := h
  refine ⟨hd, A, B, ha, hb, ht, fun e hinj => ?_⟩
  obtain ⟨π, w, hw⟩ := hr e hinj
  exact ⟨π, w, fun x y hl => hw x y (lt_of_le_of_lt he hl)⟩

private theorem product_diag {d : ℕ} (h : Fin d) {r : ℝ} (hr : 0 ≤ r)
    (l : List (StateSpace d))
    (hl : ∀ M ∈ l, (∀ i j, 0 ≤ M i j) ∧ r < M h h) :
    (∀ i j, 0 ≤ l.prod i j) ∧ 0 < l.prod h h ∧ r^l.length ≤ l.prod h h ∧
      (0 < l.length → r^l.length < l.prod h h) := by
  induction l with
  | nil =>
    simp only [List.prod_nil, List.length_nil, Matrix.one_apply, pow_zero]
    constructor
    · intro i j
      split <;> simp
    · simp
  | cons M l ih =>
    obtain ⟨hn, hp⟩ := hl M List.mem_cons_self
    obtain ⟨nn, pn, en, _⟩ := ih (fun N hN => hl N (List.mem_cons_of_mem _ hN))
    have h₁ : M h h * l.prod h h ≤ (M * l.prod) h h := by
      rw [Matrix.mul_apply]
      exact single_le_sum (f := fun j => M h j * l.prod j h)
        (fun j _ => mul_nonneg (hn _ _) (nn _ _)) (mem_univ h)
    have h₂ : r^(M :: l).length < (M * l.prod) h h := by
      rw [List.length_cons, pow_succ']
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hp en hr pn).trans_le h₁
    refine ⟨?_, (pow_nonneg hr _).trans_lt h₂, h₂.le, fun _ => h₂⟩
    intro i j
    rw [List.prod_cons, Matrix.mul_apply]
    exact sum_nonneg (fun u _ => mul_nonneg (hn _ _) (nn _ _))

private theorem cyclic_gt {k d : ℕ} (hk : 0 < k) (h : Fin d) {t : ℝ}
    (M : Fin k → StateSpace d) (hn : ∀ i a b, 0 ≤ M i a b)
    (hp : ∀ i, t^2 < M i h h) : t^(2*k) < cyclic M := by
  obtain ⟨nn, _, _, hl⟩ := product_diag h (sq_nonneg t) (List.ofFn M)
    (by
      intro m hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
      exact ⟨hn i, hp i⟩)
  rw [List.length_ofFn] at hl
  rw [pow_mul, cyclic, Matrix.trace]
  exact (hl hk).trans_le (single_le_sum (f := fun i => (List.ofFn M).prod.diag i)
    (fun i _ => nn i i) (mem_univ h))

/-- Individual invalid overlaps may be at most this large. -/
def tolerance (k d : ℕ) : ℝ :=
  (1 / (8 * (d : ℝ) * (((k-1)*d+1 : ℕ) : ℝ)))^(2*k)

end Structure


private theorem capacity_gap {k d p a : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (hp : p = (k-1)*d+1) (ha : p ≤ 2^a) :
    (d : ℝ) * ((k:ℝ)-1 + 1/(2:ℝ)^(a+1) + p * (2 * (1/(8*(d:ℝ)*p)))) < p := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpd : d ≤ p := by
    have h := Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
    rw [Nat.one_mul] at h
    omega
  have hp' : (0 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le hd hpd
  have he : (p:ℝ) = ((k:ℝ) - 1)*d+1 := by
    rw [hp, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hε : (d:ℝ) * (1/(2:ℝ)^(a+1)) ≤ 1/2 := by
    have h' : (d:ℝ) ≤ 2^a := by exact_mod_cast hpd.trans ha
    rw [pow_succ]
    field_simp
    exact h'
  have ht : (d:ℝ) * (p * (2 * (1/(8*(d:ℝ)*p)))) = 1/4 := by
    field_simp
    ring
  linarith only [ht, hε, he]

/-- One-hole weight bound applied to the state coordinates. -/
theorem states_obstruction {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X]
    [DecidableEq X] [DecidableEq Y] {k d a : ℕ} (hk : 2 ≤ k) (ha : (k-1)*d+1 ≤ 2^a)
    {R : X → Y → Z → Prop} (L : (X → Y → ℝ) →ₗ[ℝ] ℝ)
    (h1 : L (fun _ _ => 1) = 1)
    (hL : ∀ A B, |L (rect A B)| ≤ 1)
    (hh : ∀ A : Fin ((k-1)*d+1) → Finset X, ∀ B : Fin ((k-1)*d+1) → Finset Y,
      (∀ e : Fin k → Fin ((k-1)*d+1), Function.Injective e →
        ∃ w, ∀ x y, (∀ j, x ∈ A (e j) ∧ y ∈ B (e j)) → R x y w) →
      (∑ i, L (rect (A i) (B i))) ≤ (k:ℝ) - 1 + 1 / (2:ℝ)^(a+1)) :
    ¬ HasStates k d (tolerance k d) R := by
  rintro ⟨hd, A, B, hA, hB, htr, hval⟩
  let p := (k-1)*d+1
  let t := 1/(8*(d:ℝ)*p)
  have ht : 0 ≤ t := by unfold t; positivity
  let Q (i : Fin p) (j : Fin d) (x : X) (y : Y) := A i x j j * B i y j j
  have hsum (i : Fin p) (x : X) (y : Y) : ∑ j, Q i j x y = 1 := htr i x y
  have hsmall (i : Fin p) (j : Fin d) (x : X) (y : Y) : Q i j x y ≤ 1 := by
    rw [← hsum i x y]
    exact single_le_sum (f := fun h => Q i h x y)
      (fun h _ => mul_nonneg ((hA _ _).2 h h) ((hB _ _).2 h h)) (mem_univ j)
  have hcoord (j : Fin d) : (∑ i, L (Q i j)) ≤ (k:ℝ)-1 + 1/(2:ℝ)^(a+1) + p*(2*t) := by
    choose S T hst hcost using fun i : Fin p =>
      margin_round L hL ht (fun x => A i x j j) (fun y => B i y j j)
        (fun x => (hA i x).2 j j) (fun y => (hB i y).2 j j) (hsmall i j)
    have hcap : (∑ i, L (rect (S i) (T i))) ≤ (k:ℝ)-1 + 1/(2:ℝ)^(a+1) := by
      apply hh
      intro e he
      obtain ⟨π, w, hw⟩ := hval e he
      refine ⟨w, fun x y h => hw x y ?_⟩
      exact cyclic_gt (by omega) j (t := t) _
        (fun _ u v => mul_nonneg ((hA _ _).2 u v) ((hB _ _).2 u v))
        (fun i => hst _ x (h (π i)).1 y (h (π i)).2)
    calc
      _ ≤ ∑ i : Fin p, (L (rect (S i) (T i)) + 2*t) := sum_le_sum (fun i _ => hcost i)
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact add_le_add_left hcap _
  have htot : (∑ j, ∑ i, L (Q i j)) = (p : ℝ) := by
    have hstant (i : Fin p) : ∑ j, Q i j = fun _ _ => 1 := by
      funext x y
      simp only [Finset.sum_apply, hsum]
    rw [sum_comm]
    simp only [← map_sum, hstant, h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hcount := sum_le_sum (s := univ) fun j _ => hcoord j
  rw [htot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hcount
  exact (capacity_gap hk hd rfl ha).not_ge hcount


end
end Collision
