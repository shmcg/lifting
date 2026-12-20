import RR.Base

/-!
# From disjoint changes to frequency

The sampling argument is a finite counting argument. Draws are indexed by
functions, so repeated members of the original sequence keep their multiplicity.
-/
open Finset

namespace RR
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Finset ι → Bool}
namespace Sampling

private theorem load_card (f : Finset ι → Bool) : Load f (Fintype.card ι) := by
  intro W n A hn hA
  have hne (j) : (A j).Nonempty := by
    by_contra he
    have := (hA j).2
    simp [not_nonempty_iff_eq_empty.mp he] at this
  obtain ⟨x, _⟩ := hne ⟨0, hn⟩
  let m (i : ι) := #(univ.filter fun j => i ∈ A j)
  obtain ⟨i, _, hi⟩ := exists_max_image univ m ⟨x, mem_univ _⟩
  refine ⟨i, ?_⟩
  calc
    n = ∑ _j : Fin n, (1 : ℕ) := by simp
    _ ≤ ∑ j : Fin n, #(A j) := sum_le_sum fun j _ => card_pos.mpr (hne j)
    _ = ∑ i, m i := by
      simp only [m, card_filter]
      rw [sum_comm (f := fun i j => if i ∈ A j then (1 : ℕ) else 0)]
      simp
    _ ≤ ∑ _x : ι, m i := sum_le_sum hi
    _ = _ := by simp [m]

omit [Fintype ι] in
/-- Apply the load bound on any nonempty subfamily. -/
private theorem load_on {α : Type} {β : ℕ} (h : Load f β) (W : Finset ι)
    (S : Finset α) (A : α → Finset ι) (hne : S.Nonempty)
    (hA : ∀ a ∈ S, Change f W (A a)) :
    ∃ i, #S ≤ β * #(S.filter fun a => i ∈ A a) := by
  let e := S.equivFin.symm
  obtain ⟨i, hi⟩ := h W #S (fun j => A (e j)) (card_pos.mpr hne)
    (fun j => hA _ (e j).property)
  refine ⟨i, hi.trans (Nat.mul_le_mul_left _ ?_)⟩
  apply card_le_card_of_injOn (fun j => (e j).val)
  · exact fun j hj => mem_filter.mpr ⟨(e j).property, (mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ he => e.injective (Subtype.ext he)

variable {u n : ℕ}

/-- Swap two entries of a tuple with two extra independent draws. -/
private def swapOut (p q : Fin u) (z : (Fin u → Fin n) × (Fin n × Fin n)) :=
  (Function.update (Function.update z.1 p z.2.1) q z.2.2, (z.1 p, z.1 q))

private theorem swapOut_injective (p q : Fin u) (hpq : p ≠ q) :
    Function.Injective (swapOut (n := n) p q) := by
  suffices Function.LeftInverse (swapOut p q) (swapOut (n := n) p q) from
    this.injective
  rintro ⟨t, x, y⟩
  simp only [swapOut, Function.update_self, Function.update_of_ne hpq,
    Prod.mk.injEq, and_true]
  funext r
  by_cases hr : r = p
  · subst r
    simp [hpq]
  by_cases hs : r = q
  · subst r
    simp
  simp [Function.update_of_ne, hr, hs]

/-- Coordinates seen in at least two distinct positions of a tuple. -/
private def repeated (A : Fin n → Finset ι) (t : Fin u → Fin n) : Finset ι :=
  univ.filter fun i => ∃ p q, p ≠ q ∧ i ∈ A (t p) ∧ i ∈ A (t q)

private theorem mem_repeated {A : Fin n → Finset ι} {t : Fin u → Fin n} {i : ι} :
    i ∈ repeated A t ↔ ∃ p q, p ≠ q ∧ i ∈ A (t p) ∧ i ∈ A (t q) := by
  simp [repeated]

/-- A set of tuples stays closed under resampling the two positions witnessing
a repeated coordinate outside the fixed base. This includes the fibers where
one position is fixed and its entire block is part of the base. -/
private def Closed (A : Fin n → Finset ι) (W : Finset ι)
    (S : Finset (Fin u → Fin n)) : Prop :=
  ∀ t ∈ S, ∀ i ∉ W, ∀ p q, i ∈ A (t p) → i ∈ A (t q) →
    ∀ x y, Function.update (Function.update t p x) q y ∈ S

omit [Fintype ι] in
private theorem pair_count {A : Fin n → Finset ι} {W : Finset ι}
    {S : Finset (Fin u → Fin n)} (hc : Closed A W S) {i : ι} (hi : i ∉ W) (p q : Fin u) :
    #(S.filter fun t => p ≠ q ∧ i ∈ A (t p) ∧ i ∈ A (t q)) * n^2 ≤
      #S * #(univ.filter fun a => i ∈ A a)^2 := by
  by_cases hpq : p = q
  · simp [hpq]
  let I := univ.filter fun a => i ∈ A a
  let D := S.filter fun t => p ≠ q ∧ i ∈ A (t p) ∧ i ∈ A (t q)
  have h : #(D ×ˢ ((univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin n)))) ≤ #(S ×ˢ (I ×ˢ I)) := by
    apply card_le_card_of_injOn (swapOut p q) _ (swapOut_injective p q hpq).injOn
    rintro ⟨t, x, y⟩ ht
    obtain ⟨htS, _, hp, hq⟩ := mem_filter.mp (mem_product.mp ht).1
    exact mem_product.mpr ⟨hc t htS i hi p q hp hq x y, mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hp⟩, mem_filter.mpr ⟨mem_univ _, hq⟩⟩⟩
  simpa only [card_product, card_univ, Fintype.card_fin, sq, I, D] using h

private theorem repeat_count {A : Fin n → Finset ι} {W : Finset ι}
    {S : Finset (Fin u → Fin n)} (hc : Closed A W S) (i : ι) :
    #(S.filter fun t => i ∈ repeated A t \ W) * n^2 ≤
      u^2 * (#S * #(univ.filter fun a => i ∈ A a)^2) := by
  by_cases hi : i ∈ W
  · simp [hi]
  let E (r : Fin u × Fin u) := S.filter fun t =>
    r.1 ≠ r.2 ∧ i ∈ A (t r.1) ∧ i ∈ A (t r.2)
  have hs : (S.filter fun t => i ∈ repeated A t \ W) ⊆ univ.biUnion E := by
    intro t ht
    obtain ⟨htS, ht'⟩ := mem_filter.mp ht
    obtain ⟨p, q, hpq⟩ := mem_repeated.mp (mem_sdiff.mp ht').1
    exact mem_biUnion.mpr ⟨(p, q), mem_univ _, mem_filter.mpr ⟨htS, hpq⟩⟩
  calc
    _ ≤ (∑ r, #(E r)) * n^2 :=
      Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ r, #(E r) * n^2 := sum_mul _ _ _
    _ ≤ ∑ _r : Fin u × Fin u, #S * #(univ.filter fun a => i ∈ A a)^2 :=
      sum_le_sum fun r _ => pair_count hc hi r.1 r.2
    _ = _ := by simp [Fintype.card_prod, sq]

/-- Four times the collision probability, multiplied by the load parameter,
is at most one. We clear the denominators before making this comparison. -/
private theorem collision_bound {β m : ℕ} (hβ : 8 * u^2 ≤ β)
    (hm : β * m < n) : 4 * (β + 1) * u^2 * m^2 ≤ n^2 := by
  by_cases hz : β = 0
  · subst β
    have h : u^2 = 0 := by omega
    simp [h]
  calc
    _ ≤ 4 * (2 * β) * u^2 * m^2 := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      omega
    _ = (8 * u^2) * β * m^2 := by ring
    _ ≤ β * β * m^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hβ)
    _ = (β * m)^2 := by ring
    _ ≤ n^2 := Nat.pow_le_pow_left hm.le _

private theorem bad_count {β : ℕ} (h : Load f (β + 1)) (hβ : 8 * u^2 ≤ β)
    {A : Fin n → Finset ι} (hn : 0 < n)
    (hm : ∀ i, β * #(univ.filter fun a => i ∈ A a) < n)
    {W : Finset ι} {S : Finset (Fin u → Fin n)} (hc : Closed A W S) :
    4 * #(S.filter fun t => f (W ∪ repeated A t) ≠ f W) ≤ #S := by
  let B := S.filter fun t => f (W ∪ repeated A t) ≠ f W
  change 4 * #B ≤ #S
  by_cases hne : B.Nonempty
  · have hB (t) (ht : t ∈ B) : Change f W (repeated A t \ W) := by
      constructor
      · exact disjoint_left.mpr fun _ hw ht' => (mem_sdiff.mp ht').2 hw
      · rw [union_sdiff_self_eq_union]
        exact (mem_filter.mp ht).2
    obtain ⟨i, hi⟩ := load_on h W B _ hne hB
    let D := S.filter fun t => i ∈ repeated A t \ W
    have hi' : #B ≤ (β + 1) * #D := hi.trans (Nat.mul_le_mul_left _
      (card_le_card (filter_subset_filter _ (filter_subset _ _))))
    let m := #(univ.filter fun a => i ∈ A a)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n^2 by positivity)
    calc
      _ ≤ 4 * ((β + 1) * #D) * n^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi')
      _ = 4 * (β + 1) * (#D * n^2) := by ring
      _ ≤ 4 * (β + 1) * (u^2 * (#S * m^2)) :=
        Nat.mul_le_mul_left _ (repeat_count hc i)
      _ = #S * (4 * (β + 1) * u^2 * m^2) := by ring
      _ ≤ #S * n^2 := Nat.mul_le_mul_left _ (collision_bound hβ (hm i))
  · simp [not_nonempty_iff_eq_empty.mp hne]


/-- Condition on the draw at position j. A repeated coordinate outside
the enlarged base cannot occur at j, so the resampling argument still applies. -/
private theorem bad_at_position {β : ℕ} (h : Load f (β + 1)) (hβ : 8 * u^2 ≤ β)
    {A : Fin n → Finset ι} (hn : 0 < n)
    (hm : ∀ i, β * #(univ.filter fun a => i ∈ A a) < n)
    (W : Finset ι) (j : Fin u) :
    4 * #(univ.filter fun t : Fin u → Fin n =>
      f (W ∪ A (t j) ∪ repeated A t) ≠ f (W ∪ A (t j))) ≤
      #(univ : Finset (Fin u → Fin n)) := by
  let S (a : Fin n) := univ.filter fun t : Fin u → Fin n => t j = a
  have hc (a) : Closed A (W ∪ A a) (S a) := by
    intro t ht i hi p q hp hq x y
    have htj := (mem_filter.mp ht).2
    have hij : i ∉ A (t j) := by
      rw [htj]
      exact fun he => hi (mem_union_right _ he)
    have hjp : j ≠ p := fun he => hij (he.symm ▸ hp)
    have hjq : j ≠ q := fun he => hij (he.symm ▸ hq)
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [Function.update_of_ne hjq, Function.update_of_ne hjp, htj]⟩
  let B := univ.filter fun t : Fin u → Fin n =>
    f (W ∪ A (t j) ∪ repeated A t) ≠ f (W ∪ A (t j))
  have he (a) : (B.filter fun t => t j = a) =
      ((S a).filter fun t => f (W ∪ A a ∪ repeated A t) ≠ f (W ∪ A a)) := by
    ext t
    by_cases ht : t j = a
    · simp [B, S, ht]
    · simp [B, S, ht]
  have fiber (T : Finset (Fin u → Fin n)) :
      (∑ a, #(T.filter fun t => t j = a)) = #T := by
    simpa using sum_card_fiberwise_eq_card_filter T univ (fun t => t j)
  change 4 * #B ≤ _
  rw [← fiber B, ← fiber univ, mul_sum]
  apply sum_le_sum
  intro a _
  rw [he]
  exact bad_count h hβ hn hm (hc a)


/-- For each position at least half the tuples avoid both exceptional sets.
Interchanging the order of summation gives a tuple with many good positions. -/
private theorem averaging {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    {b : ℕ} (hu : 2 * b < u) (E : Finset T) (D : Fin u → Finset T)
    (hE : 4 * #E ≤ Fintype.card T) (hD : ∀ j, 4 * #(D j) ≤ Fintype.card T) :
    ∃ t, b < #(univ.filter fun j => t ∉ E ∪ D j) := by
  have hj (j) : Fintype.card T ≤ 2 * #(univ.filter fun t => t ∉ E ∪ D j) := by
    have h := card_filter_add_card_filter_not (s := univ) (fun t => t ∈ E ∪ D j)
    simp only [filter_mem_eq_inter, univ_inter, card_univ] at h
    have := card_union_le E (D j)
    specialize hD j
    omega
  by_contra! ht
  have h : u * Fintype.card T ≤ 2 * (Fintype.card T * b) := by
    calc
      _ = ∑ _j : Fin u, Fintype.card T := by simp
      _ ≤ ∑ j, 2 * #(univ.filter fun t => t ∉ E ∪ D j) := sum_le_sum fun j _ => hj j
      _ = 2 * ∑ t, #(univ.filter fun j => t ∉ E ∪ D j) := by
        rw [← mul_sum]
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ 2 * ∑ _t : T, b := Nat.mul_le_mul_left _ (sum_le_sum fun t _ => ht t)
      _ = _ := by simp
  rw [mul_comm (Fintype.card T) b, ← mul_assoc] at h
  exact hu.not_ge (Nat.le_of_mul_le_mul_right h Fintype.card_pos)

/-- Move the repeated coordinates into the base. Every position whose two
values were preserved now contributes a disjoint change. -/
private theorem count_good {b : ℕ} (hb : PackBound f b) {W : Finset ι}
    {A : Fin n → Finset ι} (hA : ∀ i, Change f W (A i))
    (t : Fin u → Fin n) (G : Finset (Fin u))
    (hG : ∀ j ∈ G, f (W ∪ repeated A t) = f W ∧
      f (W ∪ A (t j) ∪ repeated A t) = f (W ∪ A (t j))) :
    #G ≤ b := by
  let e := G.equivFin.symm
  let Z := repeated A t
  let V := W ∪ Z
  apply hb V #G (fun j => A (t (e j)) \ V)
  · intro j
    obtain ⟨hw, ha⟩ := hG _ (e j).property
    constructor
    · exact disjoint_left.mpr fun _ hv ht' => (mem_sdiff.mp ht').2 hv
    · rw [union_sdiff_self_eq_union, show V ∪ A (t (e j)) = W ∪ A (t (e j)) ∪ Z from
        union_right_comm _ _ _, ha, show f V = f W from hw]
      exact (hA _).2
  · intro r s hrs
    apply disjoint_left.mpr
    intro i hir his
    obtain ⟨hr, hnr⟩ := mem_sdiff.mp hir
    have hne : (e r).val ≠ (e s).val := fun h => hrs (e.injective (Subtype.ext h))
    have hi : i ∈ Z := mem_repeated.mpr ⟨e r, e s, hne, hr, (mem_sdiff.mp his).1⟩
    exact hnr (mem_union_right _ hi)


private theorem lower_load {b β : ℕ} (hb : PackBound f b)
    (h : Load f (β + 1)) (hβ : 8 * u^2 ≤ β) (hu : 2 * b < u) : Load f β := by
  intro W n A hn hA
  by_contra! hm
  let T := Fin u → Fin n
  let E := univ.filter fun t : T => f (W ∪ repeated A t) ≠ f W
  let D (j : Fin u) := univ.filter fun t : T =>
    f (W ∪ A (t j) ∪ repeated A t) ≠ f (W ∪ A (t j))
  have hc : Closed A W (univ : Finset T) :=
    fun _ _ _ _ _ _ _ _ _ _ => mem_univ _
  have hE : 4 * #E ≤ Fintype.card T := by
    rw [← card_univ]
    exact bad_count h hβ hn hm hc
  have hD (j) : 4 * #(D j) ≤ Fintype.card T := by
    rw [← card_univ]
    exact bad_at_position h hβ hn hm W j
  have : Nonempty T := ⟨fun _ => ⟨0, hn⟩⟩
  obtain ⟨t, ht⟩ := averaging hu E D hE hD
  apply ht.not_ge
  apply count_good hb hA t
  intro j hj
  simpa [E, D] using (mem_filter.mp hj).2

end Sampling

/-- A bound on disjoint changes gives a quadratic frequency bound on arbitrary
sequences of changes, allowing repetitions and an arbitrary common base. -/
theorem load_of_pack {b : ℕ} (hb : PackBound f b) : Load f (64 * (b + 1)^2) := by
  classical
  have hex : ∃ k, Load f k := ⟨_, Sampling.load_card f⟩
  have h := Nat.find_spec hex
  have hle : Nat.find hex ≤ 64 * (b + 1)^2 := by
    by_contra! hlt
    obtain ⟨β, he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
    rw [he] at h hlt
    have hβ : 8 * (2 * (b + 1))^2 ≤ β := by
      rw [mul_pow]
      omega
    exact Nat.find_min hex (show β < Nat.find hex by omega)
      (Sampling.lower_load hb h hβ (by omega))
  intro W n A hn hA
  obtain ⟨i, hi⟩ := h W n A hn hA
  exact ⟨i, hi.trans (Nat.mul_le_mul_right _ hle)⟩

end RR
