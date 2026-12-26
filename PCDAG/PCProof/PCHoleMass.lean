import PCProof.PCPullback

/-!
# Hole mass under restriction to the first mask

Each hole on the mask admits all off-mask completions. Counting the
completions translates its density on the mask into a bound by the
uniform full-word mass of the right-hand exceptional set.
-/

namespace PCAll
open Finset
open scoped Classical
noncomputable section
variable {I Q : Type} [DecidableEq I] [DecidableEq Q]

theorem restrictTerm_width (P : Finset (I × Q)) (p : Term (I × Q)) :
    (restrictTerm P p).1.card ≤ p.1.card := by
  apply card_le_card_of_injOn (fun i : P => i.val)
  · exact fun i hi => (mem_filter.mp hi).2
  · exact fun _ _ _ _ h => Subtype.ext h

theorem restrictTerm_image_width (P : Finset (I × Q)) {A : Set (Term (I × Q))} {r : ℕ}
    (hw : ∀ p ∈ A, p.1.card ≤ r) : ∀ q ∈ restrictTerm P '' A, q.1.card ≤ r := by
  rintro _ ⟨p,hp,rfl⟩
  exact (restrictTerm_width P p).trans (hw p hp)

theorem restrictTerm_fits (P : Finset (I × Q)) (p : Term (I × Q))
    (hp : p.1 ⊆ P) (y : Table I Q) :
    Fits (restrictTerm P p) (fun i : P => y i.val) ↔ Fits p y := by
  constructor
  · intro h i hi
    exact h ⟨i,hp hi⟩ (mem_filter.mpr ⟨mem_univ _,hi⟩)
  · exact fun h i hi => h i.val (mem_filter.mp hi).2

variable [Fintype I] [Fintype Q]

private def splitTable (P : Finset (I × Q)) :
    Table I Q ≃ ((P → Bool) × (↥(Pᶜ : Finset (I × Q)) → Bool)) where
  toFun y := (fun i => y i.val, fun i => y i.val)
  invFun z i := if h : i ∈ P then z.1 ⟨i,h⟩ else z.2 ⟨i,mem_compl.mpr h⟩
  left_inv y := by
    funext i
    by_cases h : i ∈ P <;> simp [h]
  right_inv z := by
    apply Prod.ext
    · funext i
      simp [i.property]
    · funext i
      simp [mem_compl.mp i.property]

theorem mask_density (P : Finset (I × Q)) (S : Set (P → Bool))
    (T : Finset (Table I Q))
    (lift : ∀ y : Table I Q, (fun i : P => y i.val) ∈ S → y ∈ T) :
    S.ncard / (2:ℝ)^Fintype.card P ≤ T.card / (Fintype.card (Table I Q) : ℝ) := by
  let U := ↥(Pᶜ : Finset (I × Q)) → Bool
  let e := splitTable P
  have hn : S.toFinset.card * Fintype.card U ≤ T.card := by
    rw [← card_univ, ← card_product]
    apply card_le_card_of_injOn e.symm
    · intro z hz
      apply lift
      change (e (e.symm z)).1 ∈ S
      rw [e.apply_symm_apply]
      simpa using (mem_product.mp hz).1
    · exact e.symm.injective.injOn
  have hm : Fintype.card (Table I Q) = 2^Fintype.card P * Fintype.card U := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]
  have hv : (0:ℝ) < Fintype.card (Table I Q) := by positivity
  rw [div_le_div_iff₀ (by positivity) hv, hm, Set.ncard_eq_toFinset_card',
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hh : (S.toFinset.card:ℝ) * Fintype.card U ≤ T.card := by exact_mod_cast hn
  calc
    _ = (S.toFinset.card:ℝ) * Fintype.card U * 2^Fintype.card P := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

/-- The hole fraction in `cover_with_holes` is at most the conditional
right-hand exceptional probability at this mask. -/
theorem hole_mass (P : Finset (I × Q)) (parent child : Set (Term (I × Q)))
    (H : Finset (Finset (I × Q) × Table I Q))
    (hP : ∀ p ∈ parent, p.1 ⊆ P) (hC : ∀ q ∈ child, q.1 ⊆ P)
    (h : ∀ y, (∃ p ∈ parent, Fits p y) → (¬ ∃ q ∈ child, Fits q y) → (P,y) ∈ H) :
    let holes := {z | (∃ p ∈ restrictTerm P '' parent, Fits p z) ∧
      ¬ ∃ q ∈ restrictTerm P '' child, Fits q z}
    holes.ncard / (2:ℝ)^Fintype.card P ≤
      (univ.filter fun y : Table I Q => (P,y) ∈ H).card / (Fintype.card (Table I Q) : ℝ) := by
  intro holes
  apply mask_density P holes
  intro y hy
  obtain ⟨⟨_,⟨p,hp,rfl⟩,hf⟩,hm⟩ := hy
  refine mem_filter.mpr ⟨mem_univ _,h y ⟨p,hp,(restrictTerm_fits P p (hP p hp) y).mp hf⟩ ?_⟩
  rintro ⟨q,hq,hfy⟩
  exact hm ⟨_,⟨q,hq,rfl⟩,(restrictTerm_fits P q (hC q hq) y).mpr hfy⟩

end
end PCAll
