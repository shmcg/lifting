module

public import Lifting.Collision.Model
public import Lifting.Collision.Rect

/-! # From protocol trees to the one-hole rectangle estimate -/

@[expose] public section

namespace Collision

open Cslib Cslib.Communication Finset
open scoped Classical

variable {X Y H P Z : Type} {c k a : ℕ}

/-- Equal padded transcripts imply the same output and are preserved by crossing. -/
private theorem transcript (π : Protocol X Y H) (hd : π.depth ≤ c) :
    ∃ t : X → Y → BitString c, ∀ x y x' y', t x y = t x' y' →
      π.run x y = π.run x' y' ∧ t x y' = t x y := by
  induction π generalizing c with
  | output _ => exact ⟨fun _ _ _ => false, fun _ _ _ _ _ => ⟨rfl,rfl⟩⟩
  | alice f p q hp hq =>
    rw [Protocol.depth_alice] at hd
    cases c with
    | zero => omega
    | succ c =>
      obtain ⟨u,hu⟩ := hp (c := c) (by omega)
      obtain ⟨v,hv⟩ := hq (c := c) (by omega)
      refine ⟨fun x y => Fin.cons (f x) (cond (f x) (v x y) (u x y)), ?_⟩
      intro x y x' y' h
      simp only [Fin.cons_inj, Protocol.run_alice] at h ⊢
      obtain ⟨hf,h⟩ := h
      rw [← hf] at h ⊢
      cases hfx : f x <;> simp [hfx] at h ⊢
      · exact hu x y x' y' h
      · exact hv x y x' y' h
  | bob f p q hp hq =>
    rw [Protocol.depth_bob] at hd
    cases c with
    | zero => omega
    | succ c =>
      obtain ⟨u,hu⟩ := hp (c := c) (by omega)
      obtain ⟨v,hv⟩ := hq (c := c) (by omega)
      refine ⟨fun x y => Fin.cons (f y) (cond (f y) (v x y) (u x y)), ?_⟩
      intro x y x' y' h
      simp only [Fin.cons_inj, Protocol.run_bob] at h ⊢
      obtain ⟨hf,h⟩ := h
      rw [← hf] at h ⊢
      cases hfx : f y <;> simp [hfx] at h ⊢
      · exact hu x y x' y' h
      · exact hv x y x' y' h

/-- Represent the transcripts of every tree by rectangles, padded to length `c`. -/
private theorem leaf_rects [Fintype X] [Fintype Y]
    (π : P → Protocol X Y H) (hd : ∀ p, (π p).depth ≤ c) :
    ∃ (A : H → P × BitString c → Finset X) (B : H → P × BitString c → Finset Y)
      (t : P → X → Y → BitString c),
      ∀ h i x y, x ∈ A h i ∧ y ∈ B h i ↔
        (π i.1).run x y = h ∧ t i.1 x y = i.2 := by
  classical
  choose t ht using fun p => transcript (π p) (hd p)
  let test (h : H) (i : P × BitString c) x y :=
    (π i.1).run x y = h ∧ t i.1 x y = i.2
  refine ⟨fun h i => univ.filter (fun x => ∃ y, test h i x y),
    fun h i => univ.filter (fun y => ∃ x, test h i x y), t, ?_⟩
  intro h i x y
  simp only [mem_filter, mem_univ, true_and, test]
  constructor
  · rintro ⟨⟨y',hy,hty⟩,⟨x',_,htx⟩⟩
    have hcross := (ht i.1 x y' x' y (hty.trans htx.symm)).2
    exact ⟨(ht i.1 x y x y' hcross).1.trans hy,hcross.trans hty⟩
  · intro h'
    exact ⟨⟨y,h'⟩,⟨x,h'⟩⟩

private theorem total_mass [Fintype X] [Fintype Y] [Fintype P] [Fintype H]
    [DecidableEq X] [DecidableEq Y]
    (π : P → Protocol X Y H)
    (A : H → P × BitString c → Finset X) (B : H → P × BitString c → Finset Y)
    (t : P → X → Y → BitString c)
    (hrect : ∀ h i x y, x ∈ A h i ∧ y ∈ B h i ↔
        (π i.1).run x y = h ∧ t i.1 x y = i.2)
    (L : (X → Y → ℝ) →ₗ[ℝ] ℝ) (hL : L (fun _ _ => 1) = 1) :
    (∑ h, ∑ i, L (rect (A h i) (B h i))) = Fintype.card P := by
  classical
  have hc : (∑ h, ∑ i, rect (A h i) (B h i)) =
      (Fintype.card P : ℝ) • (fun _ _ => 1 : X → Y → ℝ) := by
    funext x y
    simp only [Finset.sum_apply, rect, hrect]
    rw [sum_comm, Fintype.sum_prod_type]
    simp [ite_and]
  simpa only [map_sum, map_smul, hL, smul_eq_mul, mul_one] using congrArg L hc

/-- A real linear functional giving a one-hole bound to every compatible
list of length at most `2^a` rules out budget `a`. -/
theorem excludes_of_capacity [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {R : X → Y → Z → Prop} (hk : 2 ≤ k)
    (L : (X → Y → ℝ) →ₗ[ℝ] ℝ) (hL : L (fun _ _ => 1) = 1)
    (hcap : ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I ≤ 2^a →
      ∀ (A : I → Finset X) (B : I → Finset Y),
      (∀ e : Fin k → I, Function.Injective e → ∃ w : Z,
          ∀ x y, (∀ j, x ∈ A (e j) ∧ y ∈ B (e j)) → R x y w) →
      (∑ i, L (rect (A i) (B i))) ≤ (k:ℝ) - 1 + 1 / (2:ℝ)^(a+1)) :
    ¬ Cost k a R := by
  classical
  rintro ⟨P,H,p,h,c,π,hH,hP,hb,hd,ha⟩
  have hP' : Fintype.card H ≤ Fintype.card P := by
    have := Nat.mul_le_mul_right (Fintype.card H) (show 1 ≤ k-1 by omega)
    rw [Nat.one_mul] at this
    omega
  have hZ : Nonempty Z := by
    have := Nat.mul_le_mul_left (k-1) hH
    rw [Nat.mul_one] at this
    obtain ⟨e⟩ : Nonempty (Fin k ↪ P) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
    obtain ⟨z,_⟩ := ha e e.injective
    exact ⟨z⟩
  obtain ⟨A,B,t,ht⟩ := leaf_rects π hd
  have hI : Fintype.card (P × BitString c) ≤ 2^a := by
    rwa [Fintype.card_prod, BitString.card]
  have hone (j : H) : (∑ i, L (rect (A j i) (B j i))) ≤
      (k:ℝ) - 1 + 1 / (2:ℝ)^(a+1) := by
    apply hcap hI
    intro e he
    by_cases hu : Function.Injective (fun i => (e i).1)
    · obtain ⟨w,hw⟩ := ha _ hu
      refine ⟨w, fun x y hy => hw x y (fun r s => ?_)⟩
      exact ((ht j (e r) x y).mp (hy r)).1.trans ((ht j (e s) x y).mp (hy s)).1.symm
    · refine ⟨Classical.choice hZ, fun x y hy => False.elim (hu ?_)⟩
      intro r s hrs
      apply he
      refine Prod.ext hrs ?_
      change (e r).1 = (e s).1 at hrs
      have heq := ((ht j (e r) x y).mp (hy r)).2
      rw [hrs] at heq
      exact heq.symm.trans ((ht j (e s) x y).mp (hy s)).2
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => hone j
  rw [total_mass π A B t ht L hL, sum_const, card_univ, nsmul_eq_mul] at hs
  have hsmall : (Fintype.card H : ℝ) * (1 / (2:ℝ)^(a+1)) < 1 := by
    rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
    have hle : Fintype.card H ≤ 2^a :=
      hP'.trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos c)).trans hb)
    have hn : Fintype.card H < 2^(a+1) := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos a
      omega
    exact_mod_cast hn
  rw [hP, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one] at hs
  linarith

end Collision
