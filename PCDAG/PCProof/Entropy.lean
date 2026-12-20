import PCProof.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Correlated selectors

A direct counting proof of the vertex-cover step. Instead of using relative
entropy and max-flow, randomly color the coordinates. Conditional densities on
different colors are independent given the selected bits. Forcing the selected
coordinates to a specified color costs a factor of at most t^N.
-/

noncomputable section

namespace PCL
namespace Color

open Finset
open scoped BigOperators Classical

def mark (p : Prop) : ℝ := if p then 1 else 0

theorem mark_pos {p : Prop} (h : p) : mark p = 1 := if_pos h
theorem mark_neg {p : Prop} (h : ¬p) : mark p = 0 := if_neg h

theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by
  unfold mark
  split <;> simp

theorem mark_le_one (p : Prop) : mark p ≤ 1 := by
  unfold mark
  split <;> simp

variable {I J K A : Type}

abbrev Tab (I J A : Type) := I → J → A

def paste (S : I → J → Prop) (y z : Tab I J A) : Tab I J A :=
  fun i j => if S i j then y i j else z i j

def swapAt (S : I → J → Prop) :
    (Tab I J A × Tab I J A) ≃ (Tab I J A × Tab I J A) where
  toFun yz := (paste S yz.2 yz.1, paste S yz.1 yz.2)
  invFun yz := (paste S yz.2 yz.1, paste S yz.1 yz.2)
  left_inv := by
    intro yz
    apply Prod.ext <;> funext i j <;> simp only [paste] <;> split <;> rfl
  right_inv := by
    intro yz
    apply Prod.ext <;> funext i j <;> simp only [paste] <;> split <;> rfl

def setAt (g : I → J) (c : Tab I J A) (v : I → A) : Tab I J A :=
  fun i j => if j = g i then v i else c i j

def swapSelected (g : I → J) :
    (Tab I J A × (I → A)) ≃ (Tab I J A × (I → A)) where
  toFun cv := (setAt g cv.1 cv.2, fun i => cv.1 i (g i))
  invFun cv := (setAt g cv.1 cv.2, fun i => cv.1 i (g i))
  left_inv := by
    intro cv
    apply Prod.ext
    · funext i j
      simp only [setAt]
      split <;> simp_all
    · funext i
      simp [setAt]
  right_inv := by
    intro cv
    apply Prod.ext
    · funext i j
      simp only [setAt]
      split <;> simp_all
    · funext i
      simp [setAt]

theorem exchange {X Z : Type} [Fintype X] [Fintype Z] (e : X × Z ≃ X × Z)
    (f g : X → Z → ℝ)
    (h : ∀ x z, f x z = g (e (x,z)).1 (e (x,z)).2) :
    (𝔼 x, 𝔼 z, f x z) = (𝔼 x, 𝔼 z, g x z) := by
  rw [← expect_product', ← expect_product', univ_product_univ]
  apply Fintype.expect_equiv e
  rintro ⟨x,z⟩
  exact h x z

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem force_le [Fintype A] (g : I → J) (v : I → A) (f : Tab I J A → ℝ)
    (hf : ∀ c, 0 ≤ f c) :
    (𝔼 c, f (setAt g c v)) ≤ (Fintype.card A : ℝ) ^ Fintype.card I * (𝔼 c, f c) := by
  haveI : Nonempty (I → A) := ⟨v⟩
  have heq : (𝔼 c, 𝔼 w, f (setAt g c w)) = 𝔼 c, f c := by
    have h := exchange (swapSelected g) (fun c w => f (setAt g c w))
      (fun c _ => f c) (fun _ _ => rfl)
    simpa only [Fintype.expect_const] using h
  calc
    _ ≤ 𝔼 c, ∑ w, f (setAt g c w) := by
      apply expect_le_expect
      intro c _
      exact single_le_sum (fun i _ => hf _) (mem_univ v)
    _ = (Fintype.card (I → A) : ℝ) * (𝔼 c, 𝔼 w, f (setAt g c w)) := by
      rw [mul_expect]
      simp only [Fintype.card_mul_expect]
    _ = _ := by rw [heq, Fintype.card_fun, Nat.cast_pow]

def avg (S : I → J → Prop) (f : Tab I J Bool → ℝ) (y : Tab I J Bool) : ℝ :=
  𝔼 z, f (paste S y z)

theorem avg_nonneg (S : I → J → Prop) (f : Tab I J Bool → ℝ) (hf : ∀ y, 0 ≤ f y)
    (y : Tab I J Bool) : 0 ≤ avg S f y :=
  expect_nonneg (fun _ _ => hf _)

theorem avg_eq (S : I → J → Prop) (f : Tab I J Bool → ℝ) {y z : Tab I J Bool}
    (h : ∀ i j, S i j → y i j = z i j) : avg S f y = avg S f z := by
  unfold avg
  apply expect_congr rfl
  intro w _
  congr 1
  funext i j
  simp only [paste]
  split
  · exact h i j ‹_›
  · rfl

def addr (g : I → J) (i : I) (j : J) : Prop := j = g i

theorem avg_addr_le (g : I → J) (f : Tab I J Bool → ℝ) (hf : ∀ y, 0 ≤ f y)
    (y : Tab I J Bool) :
    avg (addr g) f y ≤ 2^Fintype.card I * (𝔼 z, f z) := by
  have h : ∀ z, paste (addr g) y z = setAt g z (fun i => y i (g i)) := by
    intro z
    funext i j
    simp only [paste, addr, setAt]
    split <;> simp_all
  unfold avg
  simp_rw [h]
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using force_le g (fun i => y i (g i)) f hf

/-- Averages against factors that do not observe the erased coordinates. -/
theorem avg_replace (S T : I → J → Prop) (hTS : ∀ i j, T i j → S i j)
    (a f : Tab I J Bool → ℝ)
    (ha : ∀ y z, (∀ i j, (S i j → T i j) → y i j = z i j) → a y = a z) :
    (𝔼 y, a y * avg S f y) = 𝔼 y, a y * avg T f y := by
  unfold avg
  simp_rw [mul_expect]
  let W := fun i j => S i j ∧ ¬ T i j
  apply exchange (swapAt W)
  intro y z
  change a y * f (paste S y z) = a (paste W z y) * f (paste T (paste W z y) (paste W y z))
  congr 1
  · apply ha
    intro i j h
    exact (if_neg (show ¬ W i j from fun hw => hw.2 (h hw.1))).symm
  · congr 1
    funext i j
    by_cases hs : S i j
    · by_cases ht : T i j <;> simp [paste, W, hs, ht]
    · have ht : ¬ T i j := fun ht => hs (hTS i j ht)
      simp [paste, W, hs, ht]

/-- Pairs with small conditional density occupy little total mass in B. -/
theorem thin (S : I → J → Prop) (f : Tab I J Bool → ℝ) {η : ℝ} (hη : 0 < η) :
    (𝔼 y, mark (avg S f y < η) * f y) ≤ η := by
  have hfull (y : Tab I J Bool) : avg (fun _ _ => True) f y = f y := by
    have hp (z : Tab I J Bool) : paste (fun _ _ => True) y z = y := by
      funext i j
      simp [paste]
    unfold avg
    simp_rw [hp]
    exact Fintype.expect_const _
  have h := avg_replace (fun _ _ => True) S (fun _ _ _ => trivial)
    (fun y => mark (avg S f y < η)) f (by
      intro y z hyz
      dsimp only
      rw [avg_eq S f (y := y) (z := z) (fun i j hij => hyz i j (fun _ => hij))])
  simp_rw [hfull] at h
  rw [h]
  apply expect_le univ_nonempty
  intro y _
  by_cases hh : avg S f y < η
  · rw [mark_pos hh, one_mul]
    exact hh.le
  · rw [mark_neg hh, zero_mul]
    exact hη.le

def shown (g : I → J) (c : Tab I J K) (k : K) (i : I) (j : J) : Prop :=
  j = g i ∨ c i j = k

/-- Products of conditional averages on different colors collapse upon integration. -/
theorem prod_avg (g : I → J) (c : Tab I J K) (f : Tab I J Bool → ℝ)
    (s : Finset K) (a : Tab I J Bool → ℝ)
    (ha : ∀ y z, (∀ i, y i (g i) = z i (g i)) → a y = a z) :
    (𝔼 y, a y * ∏ k ∈ s, avg (shown g c k) f y) =
    (𝔼 y, a y * (avg (addr g) f y)^s.card) := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert k s hk ih =>
    let h := fun y => a y * ∏ l ∈ s, avg (shown g c l) f y
    have swap := avg_replace (shown g c k) (addr g) (fun _ _ hij => Or.inl hij) h f (by
      intro y z hyz
      unfold h
      congr 1
      · exact ha y z (fun i => hyz i (g i) (fun _ => rfl))
      · apply prod_congr rfl
        intro l hl
        apply avg_eq
        intro i j hij
        apply hyz i j
        rintro (he|he)
        · exact he
        · rcases hij with hij|hij
          · exact hij
          · exact (hk ((he.symm.trans hij).symm ▸ hl)).elim)
    have hih := ih (fun y => a y * avg (addr g) f y) (by
      intro y z hyz
      dsimp only
      rw [ha y z hyz]
      congr 1
      apply avg_eq
      intro i j hij
      change j = g i at hij
      subst j
      exact hyz i)
    simp only [prod_insert hk, card_insert_of_notMem hk, pow_succ]
    calc
      _ = 𝔼 y, h y * avg (shown g c k) f y := by
        apply expect_congr rfl
        intro y _
        unfold h
        ac_rfl
      _ = _ := swap
      _ = (𝔼 y, a y * avg (addr g) f y * ∏ l ∈ s, avg (shown g c l) f y) := by
        apply expect_congr rfl
        intro y _
        unfold h
        exact mul_right_comm _ _ _
      _ = _ := hih.trans (by
        apply expect_congr rfl
        intro y _
        dsimp only
        ac_rfl)

variable [Fintype K]

theorem avg_prod_bound (g : I → J) (c : Tab I J K) (f : Tab I J Bool → ℝ)
    (hf : ∀ y, 0 ≤ f y) {d η : ℝ} (hd : (𝔼 y, f y) ≤ d) (hη : 0 < η) :
    (𝔼 y, ∏ k, (avg (shown g c k) f y / η)) ≤
    (2^Fintype.card I * d / η)^Fintype.card K := by
  have hp := prod_avg g c f univ (fun _ => 1) (by intros; rfl)
  simp only [one_mul, card_univ] at hp
  simp only [prod_div_distrib, prod_const, card_univ, ← expect_div, hp, div_pow]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hη.le _)
  apply expect_le univ_nonempty
  intro y _
  apply pow_le_pow_left₀ (avg_nonneg _ _ hf _)
  exact (avg_addr_le g f hf y).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))

def tint (c : Tab I J K) (k : K) (i : I) (j : J) : Prop :=
  c i j = k

omit [Fintype I] [DecidableEq I] [Fintype J] [Fintype K] in
theorem force_color (g : I → J) (c : Tab I J K) (k : K) :
    shown g c k = tint (setAt g c (fun _ => k)) k := by
  funext i j
  apply propext
  by_cases h : j = g i <;> simp [shown, tint, setAt, h]

/-- The cost of seeing too little of B, even for a selector depending on the table. -/
theorem thin_adaptive (G : Tab I J Bool → I → J)
    (f : Tab I J Bool → ℝ) (hf : ∀ y, 0 ≤ f y) {η : ℝ} (hη : 0 < η) (k : K) :
    (𝔼 y, 𝔼 c : Tab I J K, mark (avg (shown (G y) c k) f y < η) * f y) ≤
    (Fintype.card K : ℝ)^Fintype.card I * η := by
  haveI : Nonempty K := ⟨k⟩
  simp_rw [force_color]
  calc
    _ ≤ 𝔼 y, (Fintype.card K : ℝ)^Fintype.card I *
        (𝔼 c : Tab I J K, mark (avg (tint c k) f y < η) * f y) := by
      apply expect_le_expect
      intro y _
      exact force_le (G y) (fun _ => k)
        (fun c => mark (avg (tint c k) f y < η) * f y)
        (fun c => mul_nonneg (mark_nonneg _) (hf _))
    _ ≤ _ := by
      rw [← mul_expect, expect_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply expect_le univ_nonempty
      exact fun c _ => thin (tint c k) f hη

def loss (η : ℝ) (G : Tab I J Bool → I → J)
    (f : Tab I J Bool → ℝ) (q : (I → J) → Tab I J Bool → ℝ)
    (y : Tab I J Bool) (c : Tab I J K) : ℝ :=
  (∑ k : K, mark (avg (shown (G y) c k) f y < η) * f y) +
  ∑ g : I → J, ∏ k : K, (avg (shown g c k) (q g) y / η)

theorem loss_bound [Nonempty K] {d η : ℝ} (hη : 0 < η) (G : Tab I J Bool → I → J)
    (f : Tab I J Bool → ℝ) (q : (I → J) → Tab I J Bool → ℝ)
    (hf : ∀ y, 0 ≤ f y) (hq : ∀ g y, 0 ≤ q g y)
    (hd : ∀ g, (𝔼 y, q g y) ≤ d) :
    (𝔼 y, 𝔼 c : Tab I J K, loss η G f q y c) ≤
      (Fintype.card K : ℝ) * ((Fintype.card K : ℝ)^Fintype.card I * η) +
      (Fintype.card J : ℝ)^Fintype.card I * (2^Fintype.card I * d / η)^Fintype.card K := by
  unfold loss
  simp only [expect_add_distrib, expect_sum_comm]
  apply add_le_add
  · have h := sum_le_sum (s := (univ : Finset K)) (fun k _ => thin_adaptive G f hf hη k)
    simpa only [sum_const, card_univ, nsmul_eq_mul] using h
  · have hb (g : I → J) :
        (𝔼 y, 𝔼 c : Tab I J K, ∏ k, (avg (shown g c k) (q g) y / η)) ≤
          (2^Fintype.card I * d / η)^Fintype.card K := by
      rw [expect_comm]
      apply expect_le univ_nonempty
      exact fun c _ => avg_prod_bound g c (q g) (hq g) (hd g) hη
    have h := sum_le_sum (s := (univ : Finset (I → J))) (fun g _ => hb g)
    simpa only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Nat.cast_pow] using h

/-- At a table with a bad selector, either one color is thin in B, or the product
of conditional densities is large for the chosen bad selector. -/
theorem loss_cover {η : ℝ} (hη : 0 < η) (G : Tab I J Bool → I → J)
    (f : Tab I J Bool → ℝ) (q : (I → J) → Tab I J Bool → ℝ)
    (hf : ∀ y, 0 ≤ f y) (hq : ∀ g y, 0 ≤ q g y)
    (Y : Set (Tab I J Bool)) (hY : ∀ y ∈ Y, f y = 1)
    (hsat : ∀ y ∈ Y, ∀ z, (∀ i, z i (G y i) = y i (G y i)) → q (G y) z = f z)
    (y : Tab I J Bool) (c : Tab I J K) :
    mark (y ∈ Y) ≤ loss η G f q y c := by
  unfold loss
  have left0 (k : K) : 0 ≤ mark (avg (shown (G y) c k) f y < η) * f y :=
    mul_nonneg (mark_nonneg _) (hf _)
  have right0 (g : I → J) :
      0 ≤ ∏ k : K, (avg (shown g c k) (q g) y / η) :=
    prod_nonneg fun _ _ => div_nonneg (avg_nonneg _ _ (hq g) _) hη.le
  have lhs := sum_nonneg (s := univ) (fun k _ => left0 k)
  have rhs := sum_nonneg (s := univ) (fun g _ => right0 g)
  by_cases hy : y ∈ Y
  · rw [mark_pos hy]
    by_cases hk : ∃ k, avg (shown (G y) c k) f y < η
    · obtain ⟨k,hk⟩ := hk
      apply le_add_of_le_of_nonneg _ rhs
      refine le_trans ?_ (single_le_sum (s := univ) (fun k _ => left0 k) (mem_univ k))
      rw [mark_pos hk, hY y hy, one_mul]
    · apply le_add_of_nonneg_of_le lhs
      refine le_trans ?_ (single_le_sum (s := univ) (fun g _ => right0 g) (mem_univ (G y)))
      apply Finset.one_le_prod
      intro k _
      have he : avg (shown (G y) c k) (q (G y)) y = avg (shown (G y) c k) f y := by
        unfold avg
        apply expect_congr rfl
        intro z _
        apply hsat y hy
        intro i
        simp [paste, shown]
      rw [he, le_div_iff₀ hη, one_mul]
      exact le_of_not_gt (fun he => hk ⟨k,he⟩)
  · rw [mark_neg hy]
    exact add_nonneg lhs rhs

theorem vol_as_expect {X : Type} [Fintype X] (S : Set X) :
    vol S = 𝔼 x, mark (x ∈ S) := by
  rw [vol, Set.ncard_eq_toFinset_card', Fintype.expect_eq_sum_div_card]
  congr 1
  have h : S.toFinset = univ.filter (fun x => x ∈ S) := by ext x; simp
  rw [h]
  simp [mark]

end Color

open Color Finset
open scoped BigOperators Classical

/-- For an arbitrary exceptional relation saturated on projections inside B, remove
heavy selectors, and then all remaining incident tables. The auxiliary parameter t
is an integer number of colors, and d and η are two cutoffs for row and section mass. -/
theorem entropy_cover {I : Type} [Fintype I] [DecidableEq I] {m t : ℕ}
    [NeZero m] [NeZero t] (B : Set (I → Fin m → Bool))
    (bad : (I → Fin m) → (I → Fin m → Bool) → Prop)
    (hB : ∀ g y, bad g y → y ∈ B)
    (hsat : ∀ g y z, bad g y → z ∈ B → (∀ i, z i (g i) = y i (g i)) → bad g z)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∃ X : Set (I → Fin m), ∃ Y : Set (I → Fin m → Bool),
      (∀ g y, bad g y → g ∈ X ∨ y ∈ Y) ∧
      vol X ≤ vol {p : (I → Fin m) × (I → Fin m → Bool) | bad p.1 p.2} / d ∧
      vol Y ≤ (t:ℝ) * ((t:ℝ)^Fintype.card I * η) +
        (m:ℝ)^Fintype.card I * (2^Fintype.card I * d / η)^t := by
  let X : Set (I → Fin m) := {g | d < 𝔼 y, mark (bad g y)}
  let Y : Set (Tab I (Fin m) Bool) := {y | ∃ g, g ∉ X ∧ bad g y}
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro g y h
    by_cases hx : g ∈ X
    · exact .inl hx
    · exact .inr ⟨g,hx,h⟩
  · rw [le_div_iff₀ hd, vol_as_expect, vol_as_expect, expect_mul, ← univ_product_univ,
      expect_product]
    apply expect_le_expect
    intro g _
    change mark (g ∈ X) * d ≤ 𝔼 y, mark (bad g y)
    by_cases hg : g ∈ X
    · rw [mark_pos hg, one_mul]
      exact le_of_lt hg
    · rw [mark_neg hg, zero_mul]
      exact expect_nonneg (fun y _ => mark_nonneg _)
  · let G := fun y : Tab I (Fin m) Bool =>
      if hy : y ∈ Y then Classical.choose (show ∃ g, g ∉ X ∧ bad g y from hy)
      else fun _ => (0 : Fin m)
    have hG (y) (hy : y ∈ Y) : G y ∉ X ∧ bad (G y) y := by
      dsimp only [G]
      rw [dif_pos hy]
      exact Classical.choose_spec (show ∃ g, g ∉ X ∧ bad g y from hy)
    let f := fun y => mark (y ∈ B)
    let q := fun g y => if g ∈ X then (0 : ℝ) else mark (bad g y)
    have hf : ∀ y, 0 ≤ f y := fun _ => mark_nonneg _
    have hq : ∀ g y, 0 ≤ q g y := by
      intro g y
      unfold q
      split
      · exact le_rfl
      · exact mark_nonneg _
    have hdq (g) : (𝔼 y, q g y) ≤ d := by
      by_cases hg : g ∈ X
      · simp [q, hg, hd.le]
      · simp only [q, if_neg hg]
        exact le_of_not_gt hg
    have hy : ∀ y ∈ Y, f y = 1 :=
      fun y h => mark_pos (hB _ _ (hG y h).2)
    have hs : ∀ y ∈ Y, ∀ z, (∀ i, z i (G y i) = y i (G y i)) → q (G y) z = f z := by
      intro y hy z hz
      simp only [q, if_neg (hG y hy).1, f]
      exact congrArg mark (propext ⟨hB _ _, fun h => hsat _ _ _ (hG y hy).2 h hz⟩)
    rw [vol_as_expect]
    calc
      _ ≤ 𝔼 y, 𝔼 c : Tab I (Fin m) (Fin t), loss η G f q y c := by
        apply expect_le_expect
        intro y _
        apply le_expect univ_nonempty
        exact fun c _ => loss_cover hη G f q hf hq Y hy hs y c
      _ ≤ _ := by
        simpa only [Fintype.card_fin] using
          (loss_bound (K := Fin t) hη G f q hf hq hdq)

end PCL
