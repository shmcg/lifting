module

public import Lifting.Collision.Rect
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Positivity

/-! # Iterating a private shrinking protocol and charging discarded occurrences -/
@[expose] public section

noncomputable section
namespace Collision
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype I]
  [DecidableEq X] [DecidableEq Y] [DecidableEq I]

/-- Functional mass of the active occurrences on a transcript rectangle. -/
private def mass (L : (X → Y → ℝ) →ₗ[ℝ] ℝ) (B : I → Finset Y) (S : Finset X)
    (T : Finset Y) (U : X → Finset I) : ℝ :=
  ∑ i, L (rect (S.filter fun x => i ∈ U x) (T ∩ B i))

private theorem rect_part {J : Type} [Fintype J]
    {S : Finset X} {T : Finset Y} {s : J → Finset X} {t : J → Finset Y}
    (hs : ∀ j, s j ⊆ S) (ht : ∀ j, t j ⊆ T)
    (hc : ∀ x ∈ S, ∀ y ∈ T, ∃! j, x ∈ s j ∧ y ∈ t j) :
    rect S T = ∑ j, rect (s j) (t j) := by
  funext x y
  simp only [Finset.sum_apply]
  by_cases h : x ∈ S ∧ y ∈ T
  · obtain ⟨j,hj,hu⟩ := hc x h.1 y h.2
    rw [sum_eq_single j]
    · simp [rect, h, hj]
    · exact fun i _ hij => ite_eq_right (fun hi => hij (hu i hi))
    · simp
  · rw [sum_eq_zero]
    · simp [rect, h]
    · exact fun j _ => ite_eq_right (fun hj => h ⟨hs j hj.1, ht j hj.2⟩)

private theorem mass_part {J : Type} [Fintype J]
    (L : (X → Y → ℝ) →ₗ[ℝ] ℝ) (B : I → Finset Y) (U : X → Finset I)
    {S : Finset X} {T : Finset Y} {s : J → Finset X} {t : J → Finset Y}
    (hs : ∀ j, s j ⊆ S) (ht : ∀ j, t j ⊆ T)
    (hc : ∀ x ∈ S, ∀ y ∈ T, ∃! j, x ∈ s j ∧ y ∈ t j) :
    mass L B S T U = ∑ j, mass L B (s j) (t j) U := by
  unfold mass
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_sum]
  apply congrArg L
  refine rect_part (fun j => filter_subset_filter _ (hs j))
    (fun j => inter_subset_inter_right (ht j)) ?_
  intro x hx y hy
  obtain ⟨hx,hi⟩ := mem_filter.mp hx
  obtain ⟨hy,hb⟩ := mem_inter.mp hy
  simpa only [mem_filter, mem_inter, hi, hb, and_true] using hc x hx y hy

private theorem split_rows (L : (X → Y → ℝ) →ₗ[ℝ] ℝ) (B : I → Finset Y)
    (U : X → Finset I) (S : Finset X) (T : Finset Y) (k : ℕ) :
    L (rect S T) = L (rect (S.filter fun x => (U x).card < k) T) +
      L (rect (S.filter fun x => k ≤ (U x).card) T) ∧
    mass L B S T U = mass L B (S.filter fun x => (U x).card < k) T U +
      mass L B (S.filter fun x => k ≤ (U x).card) T U := by
  constructor
  · rw [← map_add]
    apply congrArg L
    funext x y
    by_cases h : (U x).card < k
    · simp [rect, h, Nat.not_le.mpr h]
    · simp [rect, h, Nat.le_of_not_lt h]
  · unfold mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_add]
    apply congrArg L
    funext x y
    by_cases h : (U x).card < k
    · simp [rect, h, Nat.not_le.mpr h]
    · simp [rect, h, Nat.le_of_not_lt h]

private theorem charge {ε D : ℝ} (L : (X → Y → ℝ) →ₗ[ℝ] ℝ) (B : I → Finset Y)
    (S : Finset X) (T : Finset Y) (U V : X → Finset I)
    (hV : ∀ x ∈ S, V x ⊆ U x)
    (hD : ∀ i, |L (rect (S.filter fun x => i ∈ U x ∧ i ∉ V x) (T ∩ B i))| ≤ D*ε) :
    mass L B S T U ≤ mass L B S T V + (Fintype.card I : ℝ) * (D*ε) := by
  have hi (i : I) :
      rect (S.filter fun x => i ∈ U x) (T ∩ B i) =
      rect (S.filter fun x => i ∈ V x) (T ∩ B i) +
      rect (S.filter fun x => i ∈ U x ∧ i ∉ V x) (T ∩ B i) := by
    funext x y
    by_cases hx : x ∈ S
    · by_cases hv : i ∈ V x
      · simp [rect, hx, hv, hV x hx hv]
      · simp [rect, hx, hv]
    · simp [rect, hx]
  unfold mass
  simp only [hi, map_add, sum_add_distrib]
  apply add_le_add_right
  exact (sum_le_sum fun i _ => (le_abs_self _).trans (hD i)).trans_eq (by simp)

/-- On short lists, complete each active row to exactly `k-1` copies with dummy
indicators. Each discarded column complement costs at most one rectangle error. -/
private theorem small_mass {ε : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (L : (X → Y → ℝ) →ₗ[ℝ] ℝ) (hL : ∀ A B, -ε ≤ L (rect A B))
    (B : I → Finset Y) (S : Finset X) (T : Finset Y) (U : X → Finset I)
    (hsmall : ∀ x ∈ S, (U x).card < k) :
    mass L B S T U ≤ ((k:ℝ)-1)*L (rect S T) + ((Fintype.card I:ℝ)+k)*ε := by
  let R (i : I) := S.filter fun x => i ∈ U x
  let P (j : ℕ) := S.filter fun x => j < k-1-(U x).card
  have hcount : ((k:ℝ)-1) • rect S T =
      (∑ i, rect (R i) T) + ∑ j ∈ range k, rect (P j) T := by
    funext x y
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Finset.sum_apply]
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ T
      · have hf : (range k).filter (fun j => j < k - 1 - (U x).card) =
            range (k - 1 - (U x).card) := by
          ext j
          simp only [mem_filter, mem_range]
          omega
        have hc := hsmall x hx
        simp only [rect, R, P, mem_filter, hx, hy, true_and, and_true, ite_true,
          mul_one, sum_boole, hf, card_range]
        rw [filter_mem_eq_inter, univ_inter, Nat.cast_sub (by omega : (U x).card ≤ k-1),
          Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        ring
      · simp [rect, hy]
    · simp [rect, R, P, hx]
  have hcount' := congrArg L hcount
  simp only [map_smul, map_add, map_sum, smul_eq_mul] at hcount'
  have hpad : -((k:ℝ)*ε) ≤ ∑ j ∈ range k, L (rect (P j) T) := by
    simpa using (sum_le_sum (s := range k) (fun j _ => hL (P j) T))
  have hcover : mass L B S T U ≤ (∑ i, L (rect (R i) T)) + (Fintype.card I:ℝ)*ε := by
    have hi (i : I) : L (rect (R i) (T ∩ B i)) ≤ L (rect (R i) T) + ε := by
      have hsplit : rect (R i) T = rect (R i) (T ∩ B i) + rect (R i) (T \ B i) := by
        funext x y
        by_cases hy : y ∈ B i <;> simp [rect, hy]
      rw [hsplit, map_add]
      linarith only [hL (R i) (T \ B i)]
    simpa [mass, R, sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => hi i)
  linarith only [hcover, hcount', hpad]

/-- An error budget for a subtree with at most `d` further shrinking rounds. -/
private def budget (H D c k d : ℕ) (ε : ℝ) :=
  ((H:ℝ)+1)^(d+1)*((D:ℝ)+1)*((c:ℝ)+k+1)*ε

private theorem budget_floor (H D c k d : ℕ) {ε : ℝ} (he : 0 ≤ ε) :
    ((c:ℝ)+k)*ε + (H:ℝ)*(c*(D*ε)) ≤ budget H D c k d ε := by
  have hx : 1 ≤ ((H:ℝ)+1)^d := one_le_pow₀ (by simp)
  unfold budget
  rw [pow_succ]
  calc
    _ ≤ 1*((H:ℝ)+1)*((D:ℝ)+1)*((c:ℝ)+k+1)*ε := by
      have g : 0 ≤ ((H:ℝ)*D*k + H*D + H*c + H*k + H + D*c + D*k + D + 1)*ε := by
        positivity
      linarith only [g]
    _ ≤ _ := by gcongr

private theorem budget_step (H D c k d : ℕ) {ε : ℝ} (he : 0 ≤ ε) :
    ((c:ℝ)+k)*ε + (H:ℝ)*(budget H D c k d ε + c*(D*ε)) ≤ budget H D c k (d+1) ε := by
  have h : budget H D c k (d+1) ε = ((H:ℝ)+1)*budget H D c k d ε := by
    unfold budget
    rw [pow_succ _ (d+1)]
    ring
  rw [h]
  linarith only [budget_floor H D c k d he]

/-- After `2*k` shrink steps the size decreases by at least a factor two. -/
private def rate (k : ℕ) : ℝ := 1 + 1/(2*(k:ℝ))

private theorem rate_step {k u v a j : ℕ} (hk : 2 ≤ k)
    (hu : (u:ℝ) * rate k ^ j ≤ 2^a)
    (h : 2*k*v ≤ (2*k-1)*u) :
    (v:ℝ) * rate k ^ (j+1) ≤ 2^a := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : v ≤ u :=
    Nat.le_of_mul_le_mul_left (h.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) (by omega)
  have hmul : u ≤ 2*k*u := Nat.le_mul_of_pos_left u (by omega)
  rw [Nat.sub_mul, one_mul] at h
  have hstep : (2:ℝ)*k*v + v ≤ 2*k*u := by
    exact_mod_cast (show 2*k*v + v ≤ 2*k*u by omega)
  have hfrac : (v:ℝ) * rate k ≤ u := by
    unfold rate
    field_simp
    linarith only [hstep]
  rw [pow_succ', ← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right hfrac (by unfold rate; positivity)) hu

private theorem rate_final {k u a : ℕ} (hk : 2 ≤ k)
    (hu : (u:ℝ) * rate k ^ (2*k*(a+1)) ≤ 2^a) :
    u < k := by
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc : (2:ℝ) ≤ rate k ^ (2*k) := by
    have hp : 0 < (1:ℝ)/(2*k) := by positivity
    refine le_trans ?_ (one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(2*k) by linarith) (2*k))
    push_cast
    field_simp
    linarith
  by_contra h
  have hu' : 1 ≤ (u:ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
  have h1 : (2:ℝ)^(a+1) ≤ 2^a := by
    rw [pow_mul] at hu
    exact (pow_le_pow_left₀ (by norm_num) hc (a+1)).trans
      ((le_mul_of_one_le_left (by unfold rate; positivity) hu').trans hu)
  exact (not_le.mpr (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.lt_succ_self a))) h1

/-- The leaf accounting lemma for the collision hierarchy. The hypothesis
`hstep` supplies a partition of the large rows only, with a possibly different
successor set at each private Alice input. No probability hypothesis on `L` is
used. The depth and the total error are explicit. -/
theorem iterate [Fintype X] [Fintype Y] {k a H D : ℕ} {ε : ℝ}
    (hk : 2 ≤ k) (hI : Fintype.card I ≤ 2^a) (he : 0 ≤ ε)
    (L : (X → Y → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ A B, -ε ≤ L (rect A B))
    (A : I → Finset X) (B : I → Finset Y) (G : Finset X)
    (hstep : ∀ (S : Finset X) (T : Finset Y) (U : X → Finset I),
      S ⊆ G → (∀ x ∈ S, ∀ i ∈ U x, x ∈ A i) → (∀ x ∈ S, k ≤ (U x).card) →
      ∃ (s : Fin H → Finset X) (t : Fin H → Finset Y) (V : Fin H → X → Finset I),
        (∀ j, s j ⊆ S) ∧ (∀ j, t j ⊆ T) ∧
        (∀ x ∈ S, ∀ y ∈ T, ∃! j, x ∈ s j ∧ y ∈ t j) ∧
        (∀ j, ∀ x ∈ s j, V j x ⊆ U x ∧ 2*k*(V j x).card ≤ (2*k-1)*(U x).card) ∧
        (∀ j i, |L (rect ((s j).filter fun x => i ∈ U x ∧ i ∉ V j x)
          (t j ∩ B i))| ≤ D*ε)) :
    (∑ i, L (rect (A i ∩ G) (B i))) ≤
      ((k:ℝ)-1)*L (rect G univ) +
      ((H:ℝ)+1)^(2*k*(a+1)+1)*((D:ℝ)+1)*((Fintype.card I:ℝ)+k+1)*ε := by
  have recBound (d j : ℕ) (hd : j + d = 2*k*(a+1))
      (S : Finset X) (T : Finset Y) (U : X → Finset I)
      (hG : S ⊆ G) (hA : ∀ x ∈ S, ∀ i ∈ U x, x ∈ A i)
      (hm : ∀ x ∈ S, ((U x).card:ℝ) * rate k ^ j ≤ 2^a) :
      mass L B S T U ≤ ((k:ℝ)-1)*L (rect S T) + budget H D (Fintype.card I) k d ε := by
    induction d generalizing j S T U with
    | zero =>
      rw [Nat.add_zero] at hd
      subst j
      have hsmall : ∀ x ∈ S, (U x).card < k := fun x hx => rate_final hk (hm x hx)
      refine (small_mass hk L hL B S T U hsmall).trans (add_le_add_right ?_ _)
      exact le_trans (le_add_of_nonneg_right (by positivity)) (budget_floor _ _ _ _ _ he)
    | succ d ih =>
      let P := S.filter fun x => (U x).card < k
      let Q := S.filter fun x => k ≤ (U x).card
      have hP : ∀ x ∈ P, (U x).card < k := fun _ hx => (mem_filter.mp hx).2
      have hQ : Q ⊆ S := filter_subset _ _
      obtain ⟨s,t,V,hs,ht,hpart,hV,hD⟩ := hstep Q T U
        (Subset.trans hQ hG) (fun x hx => hA x (hQ hx)) (fun _ hx => (mem_filter.mp hx).2)
      have hleaf (r : Fin H) :
          mass L B (s r) (t r) U ≤ ((k:ℝ)-1)*L (rect (s r) (t r)) +
            (budget H D (Fintype.card I) k d ε + (Fintype.card I:ℝ)*(D*ε)) := by
        have hr : s r ⊆ S := Subset.trans (hs r) hQ
        have h' := ih (j+1) (by omega) (s r) (t r) (V r)
          (Subset.trans hr hG)
          (fun x hx i hi => hA x (hr hx) i ((hV r x hx).1 hi))
          (fun x hx => rate_step hk (hm x (hr hx)) (hV r x hx).2)
        refine (charge L B (s r) (t r) U (V r) (fun x hx => (hV r x hx).1)
          (hD r)).trans ?_
        rw [← add_assoc]
        exact add_le_add_left h' _
      have hlarge :
          mass L B Q T U ≤ ((k:ℝ)-1)*L (rect Q T) +
            (H:ℝ) * (budget H D (Fintype.card I) k d ε + (Fintype.card I:ℝ)*(D*ε)) := by
        rw [mass_part L B U hs ht hpart, rect_part hs ht hpart, map_sum]
        have hh := sum_le_sum (s := univ) (fun r _ => hleaf r)
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hh
        exact hh
      have hsmall := small_mass hk L hL B P T U hP
      have ⟨hr,hmass⟩ := split_rows L B U S T k
      rw [hr, hmass, mul_add]
      refine (add_le_add hsmall hlarge).trans ?_
      rw [add_add_add_comm]
      exact add_le_add_right (budget_step _ _ _ _ _ he) _
  let U (x : X) := univ.filter fun i => x ∈ A i
  have result := recBound (2*k*(a+1)) 0 (by omega) G univ U (Subset.refl _)
    (fun _ _ _ hi => (mem_filter.mp hi).2) (by
      intro x hx
      rw [pow_zero, mul_one]
      exact_mod_cast (card_le_univ (U x)).trans hI)
  have hcols (i : I) : (G.filter fun x => i ∈ U x) = A i ∩ G := by
    ext x
    simp [U, and_comm]
  simpa only [mass, budget, hcols, univ_inter] using result

end Collision
