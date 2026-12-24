module

public import Lifting.Collision.Witness
public import Lifting.Collision.Menu
public import Lifting.Collision.Discard

/-!
# One adaptive step on an arbitrary subrectangle

The records depend on the current (private) row set. The resulting public
menu can still serve every column. A discarded active index has a short
certificate of a double collision, even if the tag Bob used was not real.
-/

@[expose] public section

namespace Collision
open Finset
open scoped Classical BigOperators
noncomputable section

variable {n ℓ k t a r b : ℕ} {I : Type} [Fintype I] [DecidableEq I]

abbrev leaves (n ℓ k t b : ℕ) :=
  Fintype.card (Common n ℓ k t) * 2^(shrinkCost k * (b+1)^2)

abbrev charges (n ℓ k t : ℕ) :=
  Fintype.card (LocalMsg n ℓ k t) * Fintype.card (Pair n)

theorem step [NeZero t] [Nonempty (Pair n)] (hk : 2 ≤ k)
    {A B : I → Finset (Raw n ℓ)} (E : EdgeData k A B)
    (hb : Fintype.card (I × LocalMsg n ℓ k t) ≤ 2^b)
    (hnum : (r : ℝ) * (1 / (t : ℝ)^2 + k * (1 / (t : ℝ)) / t + (k : ℝ)^2 / (t : ℝ)^2)
      ≤ (((8 * k : ℝ)⁻¹)^k)^2)
    {ε : ℝ} (L : (Raw n ℓ → Raw n ℓ → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ A B i j, i ≠ j → (∀ x ∈ A, ∀ y ∈ B, z x y i = z x y j) →
      |L (rect A B)| ≤ ε)
    (S T : Finset (Raw n ℓ)) (U : Raw n ℓ → Finset I)
    (hq : ∀ x ∈ S, ∀ v : Fin (k*t) → I, (∀ i, v i ∈ rows A x) →
      (univ.biUnion fun e : Fin k → Fin (k*t) => E.E (v ∘ e)).card ≤ r)
    (hU : ∀ x ∈ S, ∀ i ∈ U x, x ∈ A i) (hm : ∀ x ∈ S, k ≤ (U x).card) :
    ∃ (s : Fin (leaves n ℓ k t b) → Finset (Raw n ℓ))
      (u : Fin (leaves n ℓ k t b) → Finset (Raw n ℓ))
      (V : Fin (leaves n ℓ k t b) → Raw n ℓ → Finset I),
      (∀ j, s j ⊆ S) ∧ (∀ j, u j ⊆ T) ∧
      (∀ x ∈ S, ∀ y ∈ T, ∃! j, x ∈ s j ∧ y ∈ u j) ∧
      (∀ j, ∀ x ∈ s j, V j x ⊆ U x ∧ 2*k*(V j x).card ≤ (2*k-1)*(U x).card) ∧
      (∀ j i, |L (rect ((s j).filter fun x => i ∈ U x ∧ i ∉ V j x)
        (u j ∩ B i))| ≤ (charges n ℓ k t : ℝ)*ε) := by
  have hsub (x) (hx : x ∈ S) : U x ⊆ rows A x :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,hU x hx i hi⟩
  choose! g d hg hd hδ using fun x (hx : x ∈ S) =>
    make_tags hk E x (U x) (hsub x hx) (hm x hx) (hq x hx) hnum
  obtain ⟨s,u,V,hs,hu,hpart,hsh,hcom,hkeep⟩ :=
    menu hk hb S T U g (fun x i => (i,d x i)) Prod.fst (accepts B) hm
      (fun _ _ _ _ => rfl) hδ
  refine ⟨s,u,V,hs,hu,hpart,hsh,?_⟩
  intro j i
  obtain ⟨g₀,hg₀⟩ := hcom j
  refine discard L _ _ (fun x => d x i)
    (fun (p : Pair n) x y => z x y p.val.1 = z x y p.val.2) ?_
    (fun C D p => hL C D _ _ p.property)
  intro e y hy
  by_cases hf : distinct g₀ e y
  · refine ⟨Classical.arbitrary _,?_⟩
    intro x hx he
    obtain ⟨hx,hi,hdropped⟩ := mem_filter.mp hx
    exfalso
    apply hdropped
    refine hkeep j x hx y (mem_inter.mp hy).1 i hi ⟨(mem_inter.mp hy).2,?_⟩
    change distinct (g x) (d x i) y
    rwa [hg₀ x hx,he]
  obtain ⟨p,hp⟩ := decode hf
  refine ⟨p,?_⟩
  intro x hx he
  obtain ⟨hx,hi,-⟩ := mem_filter.mp hx
  apply hp x
  · rw [← hg₀ x hx]
    exact hg x (hs _ hx)
  · rw [← he]
    exact hd x (hs _ hx) i hi

end
end Collision
