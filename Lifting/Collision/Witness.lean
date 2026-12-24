module

public import Lifting.Collision.Records
public import Lifting.Collision.BadRows
public import Lifting.Collision.Popular

/-! # From fixed answers to low-density feasible tuples -/
@[expose] public section

namespace Collision
open Finset
open scoped Classical BigOperators
noncomputable section

variable {n ℓ k t a r : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def rows (A : I → Finset (Raw n ℓ)) (x : Raw n ℓ) := univ.filter fun i => x ∈ A i

/-- Every public edge has k+1 source labels. Only Bob's intersection
needs to be tested to decide which labels are retained. -/
structure EdgeData (k : ℕ) (A B : I → Finset (Raw n ℓ)) where
  E : (Fin k → I) → Finset (Fin n)
  size : ∀ e, (E e).card ≤ k+1
  full : ∀ e, Function.Injective e → ∀ y, (∀ j, y ∈ B (e j)) →
    (E e).card = k+1
  valid : ∀ e x y, (∀ j, x ∈ A (e j) ∧ y ∈ B (e j)) →
    ∀ i ∈ E e, ∀ j ∈ E e, z x y i = z x y j
  partner : ∀ e b, b ∈ E e → ∃ c : Fin n, b ≠ c ∧ ∃ y : Raw n ℓ, ∀ x,
    (∀ j, e j ∈ rows A x) → z x y b = z x y c

theorem make_edges (hk : 2 ≤ k) (A B : I → Finset (Raw n ℓ))
    (h : ∀ e : Fin k → I, Function.Injective e →
      ∃ w : Fin (k+1) → Fin n, Function.Injective w ∧
        ∀ x y, (∀ j, x ∈ A (e j) ∧ y ∈ B (e j)) →
          ∀ i j, z x y (w i) = z x y (w j)) :
    Nonempty (EdgeData k A B) := by
  have make (e : Fin k → I) : ∃ S : Finset (Fin n),
      S.card ≤ k+1 ∧ (Function.Injective e → ∀ y, (∀ j, y ∈ B (e j)) → S.card = k+1) ∧
      (∀ x y, (∀ j, x ∈ A (e j) ∧ y ∈ B (e j)) →
        ∀ i ∈ S, ∀ j ∈ S, z x y i = z x y j) ∧
      (∀ b ∈ S, ∃ c : Fin n, b ≠ c ∧ ∃ y : Raw n ℓ, ∀ x,
        (∀ j, e j ∈ rows A x) → z x y b = z x y c) := by
    by_cases he : Function.Injective e ∧ ∃ y, ∀ j, y ∈ B (e j)
    · obtain ⟨hinj,y,hy⟩ := he
      obtain ⟨w,hw,hwv⟩ := h e hinj
      have hc : (univ.image w).card = k+1 := by rw [card_image_of_injective _ hw]; simp
      refine ⟨_,hc.le,fun _ _ _ => hc,?_,?_⟩
      · intro x v hxy i hi j hj
        obtain ⟨i,-,rfl⟩ := mem_image.mp hi
        obtain ⟨j,-,rfl⟩ := mem_image.mp hj
        exact hwv x v hxy i j
      · intro b hb
        obtain ⟨i,-,rfl⟩ := mem_image.mp hb
        let j : Fin (k+1) := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
        have hij : i ≠ j := by
          apply Fin.ne_of_val_ne
          unfold j
          split
          · change i.val ≠ 1; omega
          · change i.val ≠ 0; assumption
        refine ⟨w j, hw.ne hij, y, ?_⟩
        exact fun x hx => hwv x y (fun l => ⟨(mem_filter.mp (hx l)).2,hy l⟩) i j
    · refine ⟨∅,by simp,fun h' y hy => False.elim (he ⟨h',y,hy⟩),by simp,by simp⟩
  choose E hs hf hv hp using make
  exact ⟨⟨E,hs,hf,hv,hp⟩⟩

abbrev Common (n ℓ k t : ℕ) := Record n ℓ ((k+1)*t^2)
abbrev LocalMsg (n ℓ k t : ℕ) := Record n ℓ (k*(k+1)*t)

/-- Bob tests membership in the column set and injectivity on the union. -/
def accepts (B : I → Finset (Raw n ℓ)) (g : Common n ℓ k t)
    (d : I × LocalMsg n ℓ k t) (y : Raw n ℓ) : Prop :=
  y ∈ B d.1 ∧ distinct g d.2 y

theorem make_tags [NeZero t] (hk : 2 ≤ k)
    {A B : I → Finset (Raw n ℓ)} (E : EdgeData k A B)
    (x : Raw n ℓ) (U : Finset I) (hU : U ⊆ rows A x) (hsize : k ≤ U.card)
    (hq : ∀ v : Fin (k*t) → I, (∀ i, v i ∈ rows A x) →
      (univ.biUnion fun e : Fin k → Fin (k*t) => E.E (v ∘ e)).card ≤ r)
    (hnum : (r : ℝ) * (1 / (t : ℝ)^2 + k * (1 / (t : ℝ)) / t + (k : ℝ)^2 / (t : ℝ)^2)
      ≤ (((8 * k : ℝ)⁻¹)^k)^2) :
    ∃ (g : Common n ℓ k t) (d : I → LocalMsg n ℓ k t),
      truthful x g ∧ (∀ i ∈ U, truthful x (d i)) ∧
      (𝔼 e : Fin k → ↥U, if Function.Injective (fun j => (e j).val) ∧
        ∃ y, ∀ j, accepts B g ((e j).val, d (e j).val) y
        then (1:ℝ) else 0) ≤ ((8*k : ℝ)⁻¹)^k := by
  have : Nonempty U := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
    exact ⟨⟨i,hi⟩⟩
  let edges (e : Fin k → U) := E.E (fun j => (e j).val)
  obtain ⟨G,J,hG,hJ,hp⟩ := popular (t := t) (by omega : 0 < k) edges
    (fun _ => E.size _) (exposed_grid (E := E.E) hq hU) hnum
  obtain ⟨g,hg⟩ := encode x G hG
  choose l hl using fun i => encode x (J i) (hJ i)
  let d (i : I) := if h : i ∈ U then l ⟨i,h⟩ else fun _ => none
  have hd (i : U) : d i.val = l i := by simp [d]
  refine ⟨g,d,fun i u h => ((hg i u).mp h).2,?_,?_⟩
  · intro i hi b u hb
    rw [hd ⟨i,hi⟩] at hb
    exact ((hl ⟨i,hi⟩ b u).mp hb).2
  · let P (e : Fin k → U) := Function.Injective (fun j => (e j).val) ∧
        ∃ y, ∀ j, accepts B g ((e j).val, d (e j).val) y
    refine le_trans (le_of_eq ?_) (hp P ?_)
    · refine expect_congr rfl fun e _ => ?_
      by_cases h : P e
      · exact (ite_eq_left h).trans (ite_eq_left h).symm
      · exact (ite_eq_right h).trans (ite_eq_right h).symm
    intro e he
    obtain ⟨hinj,y,hy⟩ := he
    let v (j : Fin k) := (e j).val
    have hxy (j) : x ∈ A (v j) ∧ y ∈ B (v j) :=
      ⟨(mem_filter.mp (hU (e j).property)).2,(hy j).1⟩
    refine ⟨E.full v hinj y (fun j => (hxy j).2),?_⟩
    intro j
    have hj : distinct g (d (e j).val) y := (hy j).2
    rw [hd] at hj
    have hin := (distinct_iff hg (hl (e j))).mp hj
    apply card_le_one.mpr
    intro i hi b hb
    exact hin (mem_inter.mp hi).2 (mem_inter.mp hb).2
      (E.valid v x y hxy i (mem_inter.mp hi).1 b (mem_inter.mp hb).1)

end
end Collision
