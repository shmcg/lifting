import PCProof.Basic

/-!
The random projection estimate. All weights are unnormalized natural numbers.
The induction squares the mass of the bad set rather than naming entire histories.
A three-term Cauchy--Schwarz inequality at each level pays the same 3^N as
Cauchy--Schwarz over all possible histories at the end.
-/

open Finset
open scoped Classical

namespace PCL.Potential

variable {I J M : Type}

theorem cauchy (s : Finset I) (f : I → ℕ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℕ)) f

/-- The next label is a free coordinate or its unique forced bit. -/
noncomputable def label (f : (M → Bool) → ℕ) (j : M) : Option Bool :=
  if h : ∃ b, ∀ u, f u ≠ 0 → u j = b then some h.choose else none

def cost : Option Bool → ℕ
  | none => 0
  | some _ => 1

lemma label_eq {f : (M → Bool) → ℕ} {j : M} {u : M → Bool}
    {b : Bool} (he : label f j = some b) (hu : f u ≠ 0) : u j = b := by
  unfold label at he
  split at he
  · rename_i h
    exact (h.choose_spec u hu).trans (Option.some.inj he)
  · contradiction

lemma label_free {f : (M → Bool) → ℕ} {j : M}
    (he : label f j = none) (b : Bool) : ∃ u, f u ≠ 0 ∧ u j = b := by
  by_contra hn
  have h : ∃ c, ∀ u, f u ≠ 0 → u j = c := by
    refine ⟨!b, fun u hu => ?_⟩
    have hne : u j ≠ b := fun h => hn ⟨u, hu, h⟩
    cases b <;> cases hval : u j <;> simp_all
  simp [label, h] at he

variable [Fintype M] [DecidableEq M]

lemma forced (f : (M → Bool) → ℕ) :
    (∑ j : M, Fintype.card M ^ cost (label f j)) * (∑ u, f u)^2 ≤
      Fintype.card M * 2^Fintype.card M * ∑ u, (f u)^2 := by
  let F := univ.filter (fun j => label f j ≠ none)
  let S := univ.filter (fun u => f u ≠ 0)
  let m := Fintype.card M
  have hS : S.card ≤ 2 ^ (Fᶜ).card := by
    have hle : S.card ≤ (univ : Finset (↥(Fᶜ) → Bool)).card := by
      apply card_le_card_of_injOn (fun u (i : ↥(Fᶜ)) => u i)
      · exact fun _ _ => mem_univ _
      · intro u hu v hv he
        funext j
        by_cases hj : j ∈ F
        · have h := (mem_filter.mp hj).2
          cases hj' : label f j with
          | none => exact (h hj').elim
          | some b =>
            exact (label_eq hj' (mem_filter.mp hu).2).trans
              (label_eq hj' (mem_filter.mp hv).2).symm
        · exact congrFun he ⟨j, mem_compl.mpr hj⟩
    simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using hle
  have hw : (∑ j : M, m ^ cost (label f j)) ≤ m * 2^F.card := by
    calc
      _ ≤ ∑ j : M, (1 + (if label f j ≠ none then 1 else 0) * m) := by
        apply sum_le_sum
        intro j _
        cases label f j <;> simp [cost]
      _ = m * (F.card + 1) := by
        rw [sum_add_distrib, ← sum_mul, sum_boole]
        simp [F, m, Nat.mul_add, Nat.mul_comm, Nat.add_comm]
      _ ≤ m * 2^F.card := Nat.mul_le_mul_left m Nat.lt_two_pow_self
  have hs : (∑ u, f u)^2 ≤ S.card * ∑ u, (f u)^2 := by
    have hp : (∑ u, f u) = ∑ u ∈ S, f u := by
      rw [show S = univ.filter (fun u => f u ≠ 0) from rfl, sum_filter]
      apply sum_congr rfl
      intro u _
      by_cases h : f u = 0 <;> simp [h]
    rw [hp]
    exact (cauchy S f).trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))
  calc
    _ ≤ (m * 2^F.card) * (2 ^ (Fᶜ).card * ∑ u, (f u)^2) :=
      Nat.mul_le_mul hw (hs.trans (Nat.mul_le_mul_right _ hS))
    _ = _ := by
      rw [← Nat.mul_assoc, Nat.mul_assoc m, ← pow_add, card_add_card_compl]


def Covered (f : (I → M → Bool) → ℕ) (g : I → M)
    (y : I → M → Bool) (d : ℕ) : Prop :=
  ∃ S : Finset I, S.card < d ∧ ∀ z : I → Bool, (∀ i ∈ S, z i = y i (g i)) →
    ∃ t, f t ≠ 0 ∧ ∀ i, t i (g i) = z i

def cons {α : Type} (u : α) (t : I → α) : Option I → α
  | none => u
  | some i => t i

lemma sum_cons {α : Type} [Fintype α] [Fintype I] [DecidableEq I]
    (p : (Option I → α) → ℕ) :
    (∑ f, p f) = ∑ u, ∑ t, p (cons u t) := by
  let e : α × (I → α) ≃ (Option I → α) :=
    { toFun := fun x => cons x.1 x.2
      invFun := fun f => (f none, fun i => f (some i))
      left_inv := fun x => by rfl
      right_inv := fun f => funext (fun i => by cases i <;> rfl) }
  rw [← Equiv.sum_comp e p, Fintype.sum_prod_type]
  rfl

lemma sum_cons' {α : Type} [Fintype α] [Fintype I] [DecidableEq I]
    (p : (Option I → α) → ℕ) :
    (∑ f, p f) = ∑ t, ∑ u, p (cons u t) := by
  rw [sum_cons, sum_comm]

noncomputable def step (f : (Option I → M → Bool) → ℕ) (j : M)
    (q : Option Bool) (t : I → M → Bool) : ℕ :=
  if label (fun u => f (cons u t)) j = q then ∑ u, f (cons u t) else 0

lemma step_realize {f : (Option I → M → Bool) → ℕ} {j : M} {q : Option Bool}
    {t : I → M → Bool} (ht : step f j q t ≠ 0) (b : Bool)
    (hb : ∀ c, q = some c → b = c) : ∃ u, f (cons u t) ≠ 0 ∧ u j = b := by
  unfold step at ht
  split at ht
  · rename_i he
    cases q with
    | none => exact label_free he b
    | some c =>
      obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero ht
      exact ⟨u, hu, (label_eq he hu).trans (hb c rfl).symm⟩
  · contradiction

lemma covered_cons [DecidableEq I] {f : (Option I → M → Bool) → ℕ} {j : M}
    {u : M → Bool} {t : I → M → Bool} {g : I → M} {d : ℕ} {q : Option Bool}
    (hu : f (cons u t) ≠ 0) (he : label (fun v => f (cons v t)) j = q)
    (hc : Covered (step f j q) g t (d - cost q)) :
    Covered f (cons j g) (cons u t) d := by
  obtain ⟨S, hS, hs⟩ := hc
  let T : Finset (Option I) := S.image some
  let W := if q = none then T else insert none T
  have hcard : W.card < d := by
    have hT : T.card ≤ S.card := card_image_le
    have hi := card_insert_le (none : Option I) T
    cases q <;> simp only [W, cost, if_true, reduceCtorEq, if_false] at * <;> omega
  refine ⟨W, hcard, ?_⟩
  intro z hz
  obtain ⟨t', ht', htz⟩ := hs (fun i => z (some i)) (by
    intro i hi
    have hm : some i ∈ T := mem_image_of_mem _ hi
    exact hz (some i) (by unfold W; split <;> simp [hm]))
  obtain ⟨u', hu', huz⟩ := step_realize ht' (z none) (by
    intro c hc
    have hm : none ∈ W := by simp [W, hc]
    exact (hz none hm).trans (label_eq (he.trans hc) hu))
  refine ⟨cons u' t', hu', ?_⟩
  rintro (_ | i)
  · exact huz
  · exact htz i

variable [Fintype I] [DecidableEq I]

noncomputable def loss (f : (I → M → Bool) → ℕ) (g : I → M) (d : ℕ) : ℕ :=
  ∑ y, if Covered f g y d then 0 else f y

lemma loss_step (f : (Option I → M → Bool) → ℕ) (j : M) (g : I → M) (d : ℕ) :
    loss f (cons j g) d ≤ ∑ q, loss (step f j q) g (d - cost q) := by
  unfold loss
  rw [sum_cons', sum_comm (s := (univ : Finset (Option Bool)))]
  refine sum_le_sum fun t _ => ?_
  let q := label (fun u => f (cons u t)) j
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ q))
  by_cases hc : Covered (step f j q) g t (d - cost q)
  · rw [if_pos hc]
    apply le_of_eq
    apply sum_eq_zero
    intro u _
    by_cases hu : f (cons u t) = 0
    · simp [hu]
    · exact if_pos (covered_cons hu rfl hc)
  · rw [if_neg hc, step, if_pos (show label (fun u => f (cons u t)) j = q from rfl)]
    exact sum_le_sum fun _ _ => by split <;> simp

lemma step_bound (f : (Option I → M → Bool) → ℕ) :
    (∑ j, ∑ q, Fintype.card M ^ cost q * ∑ t, (step f j q t)^2) ≤
      Fintype.card M * 2 ^ Fintype.card M * ∑ y, (f y)^2 := by
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset M))]
  simp_rw [sum_comm (s := (univ : Finset M))]
  rw [sum_comm (s := (univ : Finset (Option Bool))), sum_cons']
  apply sum_le_sum
  intro t _
  rw [sum_comm]
  have h := forced (fun u => f (cons u t))
  rw [sum_mul] at h
  simp_rw [mul_sum] at h
  convert h using 1
  apply sum_congr rfl
  intro j _
  simp [step, ite_pow, mul_ite]


def Est (M I : Type) [Fintype M] [DecidableEq M] [Fintype I] : Prop :=
  ∀ [DecidableEq I] (f : (I → M → Bool) → ℕ) (d : ℕ),
    (∑ g, Fintype.card M ^ d * (loss f g d)^2) ≤
    (3 * (Fintype.card M * 2^Fintype.card M)) ^ Fintype.card I * ∑ y, f y ^ 2

omit [Fintype M] [DecidableEq M] [Fintype I] [DecidableEq I] in
lemma covered_transport (e : I ≃ J) {f : (J → M → Bool) → ℕ}
    {g : I → M} {y : I → M → Bool} {d : ℕ}
    (hc : Covered (fun t => f (t ∘ e.symm)) g y d) :
    Covered f (g ∘ e.symm) (y ∘ e.symm) d := by
  obtain ⟨S, hS, hs⟩ := hc
  refine ⟨S.map e.toEmbedding, by simpa using hS, ?_⟩
  intro z hz
  obtain ⟨t, ht, hp⟩ := hs (z ∘ e) (by
    intro i hi
    have hi' := hz (e i) (mem_map_of_mem e.toEmbedding hi)
    simpa using hi')
  refine ⟨t ∘ e.symm, ht, ?_⟩
  intro i
  simpa using hp (e.symm i)

lemma est_transport [Fintype J] (e : I ≃ J) (ih : Est M I) : Est M J := by
  intro inst f d
  let eg := e.arrowCongr (Equiv.refl M)
  let ey := e.arrowCongr (Equiv.refl (M → Bool))
  let f' := fun t => f (ey t)
  rw [← Equiv.sum_comp eg, ← Fintype.card_congr e, ← Equiv.sum_comp ey]
  refine le_trans ?_ (ih f' d)
  refine sum_le_sum fun g _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  unfold loss
  rw [← Equiv.sum_comp ey]
  refine sum_le_sum fun y _ => ?_
  by_cases hc : Covered f' g y d
  · rw [if_pos (show Covered f (eg g) (ey y) d from covered_transport e hc)]
    simp
  · rw [if_neg hc]
    split
    · simp
    · exact le_rfl

lemma est_base : Est M PEmpty := by
  intro inst f d
  have hc : ∀ g : PEmpty → M, ∀ y, d ≠ 0 → f y ≠ 0 → Covered f g y d := by
    intro g y hd hy
    exact ⟨∅, by simp [Nat.pos_of_ne_zero hd], fun _ _ => ⟨y, hy, fun i => i.elim⟩⟩
  by_cases hd : d = 0
  · subst d
    simp [loss, Covered]
  · have hz : ∀ g, loss f g d = 0 := by
      intro g
      apply sum_eq_zero
      intro y _
      by_cases hy : f y = 0
      · simp [hy]
      · exact if_pos (hc g y hd hy)
    simp [hz]

lemma est_step (hm : 0 < Fintype.card M) (ih : Est M I) : Est M (Option I) := by
  let inst0 : DecidableEq (Option I) := inferInstance
  intro inst f d
  have hinst : inst = inst0 := Subsingleton.elim _ _
  subst inst
  let m := Fintype.card M
  let C := 3 * (m * 2^m)
  let R := C ^ Fintype.card I
  let H := fun j q g => loss (step f j q) g (d-cost q)
  rw [sum_cons, Fintype.card_option, pow_succ]
  calc
    _ ≤ ∑ j, ∑ g, ∑ q, (3 * m ^ cost q) * (m ^ (d-cost q) * H j q g ^ 2) := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro g _
      have h : (loss f (cons j g) d)^2 ≤ 3 * ∑ q, H j q g ^ 2 := by
        apply (Nat.pow_le_pow_left (loss_step f j g d) 2).trans
        simpa [H] using cauchy univ (fun q => H j q g)
      refine (Nat.mul_le_mul_left _ h).trans ?_
      rw [← mul_assoc, mul_sum]
      refine sum_le_sum fun q _ => ?_
      have hmd : m ^ d ≤ m ^ cost q * m ^ (d - cost q) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right hm (by omega)
      change m^d * 3 * _ ≤ _
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 3 hmd)).trans (by apply le_of_eq; ring)
    _ = ∑ j, ∑ q, (3 * m ^ cost q) * ∑ g, (m ^ (d-cost q) * H j q g ^ 2) := by
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ j, ∑ q, (3 * m ^ cost q) * (R * ∑ t, (step f j q t)^2) := by
      refine sum_le_sum fun j _ => sum_le_sum fun q _ => ?_
      exact Nat.mul_le_mul_left _ (ih (step f j q) (d - cost q))
    _ = (R * 3) * ∑ j, ∑ q, (m ^ cost q) * ∑ t, (step f j q t)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      ring
    _ ≤ (R * 3) * (m * 2^m * ∑ y, f y ^ 2) :=
      Nat.mul_le_mul_left _ (step_bound f)
    _ = _ := by
      change _ = R * (3 * (m * 2^m)) * _
      ring

omit [DecidableEq I] in
theorem est (hm : 0 < Fintype.card M) : Est M I := by
  refine Fintype.induction_empty_option (P := fun I => Est M I) ?_ est_base ?_ I
  · intro A B _ e ih
    letI := Fintype.ofEquiv B e.symm
    intro _ f d
    exact est_transport e ih f d
  · intro A _ ih _ f d
    exact est_step hm ih f d



end PCL.Potential

namespace PCL

open Potential

/-- Lemma 1 in counting form, with m in place of m / 2. -/
theorem independent_bound {I : Type} [Fintype I] [DecidableEq I]
    (m r : ℕ) (hm : 0 < m) (B : Set (I → Fin m → Bool)) :
    m ^ (r+1) * ((univ.filter
      (fun p : (I → Fin m) × (I → Fin m → Bool) => Bad r B p.1 p.2)).card)^2 ≤
    3 ^ Fintype.card I * (Fintype.card ((I → Fin m) × (I → Fin m → Bool)))^2 := by
  let f : (I → Fin m → Bool) → ℕ := fun y => if y ∈ B then 1 else 0
  have hcard :
      (univ.filter (fun p : (I → Fin m) × (I → Fin m → Bool) => Bad r B p.1 p.2)).card =
        ∑ g, loss f g (r+1) := by
    trans ∑ p : (I → Fin m) × (I → Fin m → Bool), if Bad r B p.1 p.2 then 1 else 0
    · simp
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun g _ => ?_
    unfold loss
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ B
    · simp only [Bad, Covered, hy, f, Nat.lt_succ_iff, funext_iff, true_and]
      rw [ite_not]
      simp
    · simp [Bad, hy, f]
  let C := Fintype.card (I → Fin m)
  let T := Fintype.card (I → Fin m → Bool)
  have hf : (∑ y, f y ^ 2) ≤ T := by
    calc
      _ ≤ ∑ _ : (I → Fin m → Bool), (1 : ℕ) := by
        apply sum_le_sum
        intro y _
        unfold f
        split <;> simp
      _ = T := by simp [T]
  have he := est (M := Fin m) (I := I) (by simpa) f (r+1)
  simp only [Fintype.card_fin] at he
  rw [hcard]
  calc
    _ ≤ m ^ (r + 1) * (C * ∑ g, loss f g (r+1) ^ 2) := by
      apply Nat.mul_le_mul_left
      simpa [C] using cauchy univ (fun g => loss f g (r+1))
    _ = C * (∑ g, m^(r+1) * loss f g (r+1) ^ 2) := by
      rw [← mul_sum, mul_left_comm]
    _ ≤ C * ((3 * (m * 2^m)) ^ Fintype.card I * T) :=
      Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_left _ hf))
    _ = _ := by
      simp only [C, T, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, mul_pow]
      ring

end PCL

