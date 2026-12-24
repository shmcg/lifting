module

public import Lifting.Collision.Dimension
import Mathlib.Algebra.Order.Star.Real

/-! # Coordinate states for the larger arity

A raw share labels a possible one-way message, giving one private hole per
share per source pigeon. A special pigeon for the actual message moves to
its public destination. Every destination event is then rectangular.
-/

@[expose] public section

namespace Collision

noncomputable section

open Finset

variable {n ℓ k d : ℕ}

private def coord (i : Fin d) : StateSpace d :=
  Matrix.diagonal fun j => if i = j then 1 else 0

private theorem coord_product (l : List (Fin d)) :
    (l.map coord).prod = Matrix.diagonal (fun h => if ∀ i ∈ l, i = h then 1 else 0) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, coord, Matrix.diagonal_mul_diagonal]
    congr 1
    funext h
    by_cases he : i = h <;> simp [he]

private theorem coord_common {f : Fin k → Fin d}
    (h : 0 < cyclic (fun i => coord (f i))) : ∃ u, ∀ i, f i = u := by
  change 0 < (List.ofFn (coord ∘ f)).prod.trace at h
  rw [← List.map_ofFn, coord_product, Matrix.trace_diagonal] at h
  by_contra hn
  refine h.ne' (Finset.sum_eq_zero (fun a _ => ?_))
  apply ite_eq_right
  exact fun ha => hn ⟨a, fun i => ha (f i) (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩


private theorem diag_pos (f : Fin d → ℝ) (h : ∀ i, 0 ≤ f i) :
    (Matrix.diagonal f).PosSemidef ∧ ∀ i j, 0 ≤ Matrix.diagonal f i j := by
  refine ⟨Matrix.PosSemidef.diagonal h, fun i j => ?_⟩
  rw [Matrix.diagonal_apply]
  split
  · exact h _
  · exact le_rfl

/-- Rectangular destination events give diagonal PSD states directly. -/
theorem states_of_rectangles {X Y Z P H : Type} [Fintype P] [Fintype H]
    (R : X → Y → Z → Prop) (dest : P → X → Y → H) (hd : 0 < d)
    (hp : Fintype.card P = (k-1)*d+1) (hh : Fintype.card H = d)
    (hrect : ∀ p x x' y y' h, dest p x y' = h → dest p x' y = h → dest p x y = h)
    (hlabel : ∀ e : Fin k → P, Function.Injective e →
      ∃ w : Z, ∀ x y h, (∀ i, dest (e i) x y = h) → R x y w) :
    HasStates k d 0 R := by
  classical
  let τ : Fin ((k-1)*d+1) ≃ P := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hp])
  let σ : H ≃ Fin d := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hh])
  let a p x (h : Fin d) : ℝ := if ∃ y, dest (τ p) x y = σ.symm h then 1 else 0
  let b p y (h : Fin d) : ℝ := if ∃ x, dest (τ p) x y = σ.symm h then 1 else 0
  let A p x := Matrix.diagonal (a p x)
  let B p y := Matrix.diagonal (b p y)
  have he p x y : (A p x).hadamard (B p y) = coord (σ (dest (τ p) x y)) := by
    unfold A B coord
    rw [Matrix.diagonal_hadamard_diagonal]
    congr 1
    funext h
    simp only [Pi.mul_apply, ← Equiv.eq_symm_apply]
    by_cases hd' : dest (τ p) x y = σ.symm h
    · simp [a,b,hd', show ∃ y', dest (τ p) x y' = σ.symm h from ⟨y,hd'⟩,
        show ∃ x', dest (τ p) x' y = σ.symm h from ⟨x,hd'⟩]
    · rw [ite_eq_right hd']
      unfold a b
      split
      · next hy =>
        obtain ⟨y',hy'⟩ := hy
        rw [ite_eq_right (show ¬ ∃ x', dest (τ p) x' y = σ.symm h from by
          rintro ⟨x',hx'⟩
          exact hd' (hrect _ x x' y y' _ hy' hx')), mul_zero]
      · exact zero_mul _
  refine ⟨hd, A, B, fun _ _ => diag_pos _ (fun _ => ?_),
    fun _ _ => diag_pos _ (fun _ => ?_), ?_, ?_⟩
  · unfold a
    split <;> simp
  · unfold b
    split <;> simp
  · intro i x y
    rw [he, coord, Matrix.trace_diagonal]
    simp
  intro e hinj
  obtain ⟨w,hw⟩ := hlabel (τ ∘ e) (τ.injective.comp hinj)
  refine ⟨Equiv.refl _, w, fun x y ht => ?_⟩
  simp only [Equiv.refl_apply, he] at ht
  obtain ⟨u,hu⟩ := coord_common ht
  exact hw x y (σ.symm u) fun i => σ.eq_symm_apply.mpr (hu i)


namespace PublicRoute

private abbrev Slot (k n ℓ : ℕ) := Fin n ⊕ Fin k × (Fin n × (Fin ℓ → Symbol))
private abbrev Bin (n ℓ : ℕ) := (Fin ℓ → Bool) ⊕ (Fin n × (Fin ℓ → Symbol))

private def src : Slot k n ℓ → Fin n
  | .inl i => i
  | .inr (_,i,_) => i

private def tag [NeZero k] : Slot k n ℓ → Fin k
  | .inl _ => 0
  | .inr (r,_) => r

private def route [NeZero k] (p : Slot k n ℓ) (x y : Raw n ℓ) : Bin n ℓ :=
  match p with
  | .inl i => .inr (i,x i)
  | .inr (r,i,a) =>
    if r = 0 ∧ x i = a then
      .inl (fun j => Cslib.Communication.Conical.maskedIP (a j) (y i j))
    else .inr (i,a)

private theorem rectangular [NeZero k] (p : Slot k n ℓ) (x x' y y' : Raw n ℓ) (h : Bin n ℓ)
    (ha : route p x y' = h) (hb : route p x' y = h) : route p x y = h := by
  rcases p with i | ⟨r,i,a⟩
  · exact ha
  · cases h with
    | inl w =>
      simp only [route] at ha hb ⊢
      split at ha <;> split at hb <;> simp_all
    | inr v =>
      simp only [route] at ha ⊢
      split at ha
      · contradiction
      · simp_all

private theorem private_inj [NeZero k] {p q : Slot k n ℓ} {x y : Raw n ℓ}
    {v : Fin n × (Fin ℓ → Symbol)}
    (hp : route p x y = .inr v) (hq : route q x y = .inr v)
    (he : tag p = tag q) : p = q := by
  rcases p with i | ⟨r,i,a⟩ <;> rcases q with j | ⟨s,j,b⟩ <;>
    simp only [route,tag] at hp hq he
  · exact congrArg Sum.inl (congrArg Prod.fst (Sum.inr.inj (hp.trans hq.symm)))
  · split at hq
    · contradiction
    · next hn =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (hp.trans hq.symm))
      exact (hn ⟨he.symm, rfl⟩).elim
  · split at hp
    · contradiction
    · next hn =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (hp.trans hq.symm))
      exact (hn ⟨he, rfl⟩).elim
  · split at hp
    · contradiction
    split at hq
    · contradiction
    exact congrArg Sum.inr (congrArg₂ Prod.mk he (Sum.inr.inj (hp.trans hq.symm)))

private theorem public_slot [NeZero k] {p : Slot k n ℓ} {x y : Raw n ℓ}
    {w : Fin ℓ → Bool} (hp : route p x y = .inl w) :
    p = .inr (0,src p,x (src p)) ∧ z x y (src p) = w := by
  rcases p with i | ⟨r,i,a⟩
  · contradiction
  · simp only [route] at hp
    split at hp
    · next h =>
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨rfl,Sum.inl.inj hp⟩
    · contradiction


private theorem public_only [NeZero k] {e : Fin (k+1) → Slot k n ℓ}
    (hi : Function.Injective e) {x y : Raw n ℓ} {h : Bin n ℓ}
    (ht : ∀ i, route (e i) x y = h) :
    Function.Injective (src ∘ e) ∧ ∀ i j, z x y (src (e i)) = z x y (src (e j)) := by
  cases h with
  | inl w =>
    have he (i) := public_slot (ht i)
    refine ⟨fun i j hij => hi ?_, fun i j => (he i).2.trans (he j).2.symm⟩
    change src (e i) = src (e j) at hij
    exact (he i).1.trans ((congrArg (fun a => Sum.inr (0, a, x a)) hij).trans (he j).1.symm)
  | inr v =>
    have hinj : Function.Injective (tag ∘ e) :=
      fun i j hij => hi (private_inj (ht i) (ht j) hij)
    have hc := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, Fintype.card_fin] at hc
    omega

private theorem label [NeZero k]
    (e : Fin (k+1) → Slot k (k * 2^ℓ + 1) ℓ) (hi : Function.Injective e) :
    ∃ w, ∀ x y h, (∀ i, route (e i) x y = h) → Problem k ℓ x y w := by
  by_cases hc : ∃ x y h, ∀ i, route (e i) x y = h
  · obtain ⟨x,y,h,ht⟩ := hc
    exact ⟨⟨src ∘ e, (public_only hi ht).1⟩,
      fun _ _ _ ht' => (public_only hi ht').2⟩
  · have h : k + 1 ≤ k * 2^ℓ + 1 := Nat.succ_le_succ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    exact ⟨Fin.castLEEmb h, fun x y u hu => (hc ⟨x,y,u,hu⟩).elim⟩

private theorem card_share (ℓ : ℕ) : Fintype.card (Fin ℓ → Symbol) = (2^ℓ)^15 := by
  rw [Fintype.card_fun, Fintype.card_fin]
  unfold Symbol
  rw [Fintype.card_prod, Cslib.BitString.card, Fintype.card_bool,
    show (2:ℕ)^14 * 2 = 2^15 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm]

end PublicRoute

open PublicRoute in
/-- The arity-(k+1) model admits exact PSD states of dimension degree 16 in N=2^ℓ. -/
theorem dimension_upper (k ℓ : ℕ) (hk : 0 < k) :
    HasStates (k+1) (2^ℓ + (k*2^ℓ+1)*(2^ℓ)^15) 0 (Problem k ℓ) := by
  let : NeZero k := ⟨hk.ne'⟩
  refine states_of_rectangles _ (route (k := k)) (by positivity) ?_ ?_ rectangular label
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, card_share, Nat.add_sub_cancel]
    ring
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_share,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

end

end Collision
