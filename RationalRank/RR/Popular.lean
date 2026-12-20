import Mathlib.Algebra.BigOperators.Fin
import RR.Rank

open Finset

namespace RR

/-! The popular block argument with integer weights. -/

/-- A finite geometric bound, stated after clearing denominators. -/
private theorem growth_aux (m n : ℕ) (h : n ≤ m) :
    (m+1)^n * (m+1-n) ≤ m^n * (m+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : n ≤ m := by omega
    have hstep : (m+1) * (m+1-(n+1)) ≤ (m+1-n) * m := by
      rw [show m+1-(n+1) = m-n by omega, show m+1-n = m-n+1 by omega]
      rw [add_mul, add_mul, one_mul, one_mul, mul_comm m (m-n)]
      exact Nat.add_le_add_left (Nat.sub_le _ _) _
    rw [pow_succ, pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ hstep).trans (by
      rw [← mul_assoc, mul_right_comm (m^n)]
      exact Nat.mul_le_mul_right m (ih hn))

private theorem growth_half (u : ℕ) (hu : 0 < u) :
    (2*u+1)^u < (2*u)^u * 2 := by
  let d := 2*u+1-u
  have hd : 2*u+1 < 2*d := by unfold d; omega
  have ha := growth_aux (2*u) u (by omega)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
  calc
    (2*u+1)^u * d ≤ (2*u)^u * (2*u+1) := ha
    _ < (2*u)^u * (2*d) := Nat.mul_lt_mul_of_pos_left hd (by positivity)
    _ = (2*u)^u * 2 * d := (mul_assoc _ _ _).symm

private theorem growth (β K : ℕ) (hb : 0 < β) (s : ℕ) (hs : s < 2^(2*K)) :
    (4*β+1)^(4*β*K) * s < (4*β)^(4*β*K) * 2^(4*K) := by
  have half : (4*β+1)^(2*β) ≤ (4*β)^(2*β) * 2 := by
    simpa only [← mul_assoc, show 2*2 = 4 by decide] using
      (growth_half (2*β) (by positivity)).le
  have h : (4*β+1)^(4*β*K) ≤ (4*β)^(4*β*K) * 2^(2*K) := by
    have he : 4*β*K = 2*β*(2*K) := by ring
    rw [he, pow_mul, pow_mul (4*β), ← mul_pow]
    exact Nat.pow_le_pow_left half _
  calc
    _ ≤ (4*β)^(4*β*K) * 2^(2*K) * s := Nat.mul_le_mul_right _ h
    _ < (4*β)^(4*β*K) * 2^(2*K) * 2^(2*K) :=
      Nat.mul_lt_mul_of_pos_left hs (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_add, show 2*K+2*K = 4*K by omega]

variable {𝔽 : Type} [Field 𝔽] {ι : Type} [DecidableEq ι]

/-- Load of one bit in a sequence of sampled blocks. -/
private def freq {n : ℕ} (L : Fin n → Finset ι) (j : ι) :=
  (univ.filter fun i => j ∈ L i).card

private theorem freq_cons {n : ℕ} (L : Fin n → Finset ι) (B : Finset ι) (j : ι) :
    freq (n := n+1) (Fin.cons B L) j = (if j ∈ B then 1 else 0) + freq L j := by
  unfold freq
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp

/-- Average over the labels to choose one block whose doubling cost is small. -/
private theorem choose_good (D S : Finset (Finset ι)) (A E : Finset ι → Finset ι)
    (w : Finset ι → ℕ) (m : ℕ) (hD : D.Nonempty)
    (h : ∀ C ∈ S, m * (D.filter fun x => E C ⊆ A x).card ≤ D.card) :
    ∃ x ∈ D, m * (∑ C ∈ S, if E C ⊆ A x then 2^(w C) else 0) ≤
      ∑ C ∈ S, 2^(w C) := by
  by_contra hn
  push Not at hn
  have hlt := sum_lt_sum_of_nonempty hD hn
  apply hlt.not_ge
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_comm, mul_sum, mul_sum]
  apply sum_le_sum
  intro C hC
  rw [← sum_filter, sum_const, smul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (h C hC)

/-- Inductively choose blocks. We retain one nonempty subset of each initial
set. Every bit surviving in that subset has appeared in exactly its doubling
steps. All the weights together satisfy the geometric bound. -/
private theorem steps (D S : Finset (Finset ι)) (A : Finset ι → Finset ι)
    (m k : ℕ) (P : ℕ → Finset ι → Prop) (hD : D.Nonempty)
    (hinit : ∀ C ∈ S, C.Nonempty ∧ P 2 C)
    (hskip : ∀ n B, P n B → P (n+1) B)
    (hstep : ∀ n B, P n B → ∀ x ∈ D, P (n+1) (B \ A x))
    (hrare : ∀ n ≤ k, ∀ B : Finset ι, B.Nonempty → P (n+2) B →
      m * (D.filter fun x => B ⊆ A x).card ≤ D.card) :
    ∀ n ≤ k, ∃ (L : Fin n → Finset ι) (E : Finset ι → Finset ι) (w : Finset ι → ℕ),
      (∀ i, ∃ x ∈ D, L i = A x) ∧
      (∀ C ∈ S, E C ⊆ C ∧ (E C).Nonempty ∧ P (n+2) (E C) ∧
        ∀ j ∈ E C, freq L j = w C) ∧
      m^n * (∑ C ∈ S, 2^(w C)) ≤ (m+1)^n * S.card := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨Fin.elim0, id, fun _ => 0, fun i => i.elim0, ?_, ?_⟩
    · intro C hC
      obtain ⟨he, hp⟩ := hinit C hC
      refine ⟨Subset.rfl, he, hp, ?_⟩
      simp [freq]
    · simp
  | succ n ih =>
    intro hn
    obtain ⟨L, E, w, hL, hE, hw⟩ := ih (by omega)
    obtain ⟨x, hx, hgood⟩ := choose_good D S A E w m hD fun C hC =>
      hrare n (by omega) (E C) (hE C hC).2.1 (hE C hC).2.2.1
    let E' := fun C => if E C ⊆ A x then E C else E C \ A x
    let w' := fun C => if E C ⊆ A x then w C + 1 else w C
    refine ⟨Fin.cons (A x) L, E', w', ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨x, hx, rfl⟩
      | succ i => simpa using hL i
    · intro C hC
      obtain ⟨hs, he, hp, hf⟩ := hE C hC
      by_cases hh : E C ⊆ A x
      · simp only [E', w', ite_eq_left hh]
        refine ⟨hs, he, hskip _ _ hp, ?_⟩
        intro j hj
        rw [freq_cons, ite_eq_left (hh hj), hf j hj, add_comm]
      · simp only [E', w', ite_eq_right hh]
        refine ⟨sdiff_subset.trans hs, sdiff_nonempty.mpr hh, hstep _ _ hp x hx, ?_⟩
        intro j hj
        obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
        rw [freq_cons, ite_eq_right hj', hf j hj, zero_add]
    · let W := ∑ C ∈ S, 2^(w C)
      let T := ∑ C ∈ S, if E C ⊆ A x then 2^(w C) else 0
      have heq : (∑ C ∈ S, 2^(w' C)) = W + T := by
        unfold W T
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro C _
        by_cases hh : E C ⊆ A x
        · simp [w', hh, pow_succ, mul_two]
        · simp [w', hh]
      rw [heq, pow_succ, pow_succ]
      calc
        _ = m^n * (m*W + m*T) := by ring
        _ ≤ m^n * (m*W + W) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hgood _)
        _ = (m+1) * (m^n * W) := by ring
        _ ≤ (m+1) * ((m+1)^n * S.card) := Nat.mul_le_mul_left _ hw
        _ = _ := by ring

variable {f : Finset ι → Bool} {W Z : Finset ι}

/-- Extract an inclusion-minimal change, even when the set being added
has some elements already present at the base. -/
theorem exists_minimal_change (hf : f (W ∪ Z) ≠ f W) : ∃ C, Minimal f W C ∧ C ⊆ Z := by
  let T := (Z \ W).powerset.filter fun C => f (W ∪ C) ≠ f W
  have ht : T.Nonempty :=
    ⟨Z \ W, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, by
      rwa [union_sdiff_self_eq_union]⟩⟩
  obtain ⟨C, hC, hm⟩ := exists_min_image T card ht
  obtain ⟨hCZ, hC'⟩ := mem_filter.mp hC
  have hc := mem_powerset.mp hCZ
  refine ⟨C, ⟨⟨disjoint_of_subset_right hc disjoint_sdiff, hC'⟩, ?_⟩,
    hc.trans sdiff_subset⟩
  intro B hB
  by_contra hne
  exact (card_lt_card hB).not_ge
    (hm B (mem_filter.mpr ⟨mem_powerset.mpr (hB.1.trans hc), hne⟩))

private theorem change_nonempty {C : Finset ι} (h : Change f W C) : C.Nonempty := by
  apply ne_empty_iff_nonempty.mp
  intro he
  exact h.2 (by rw [he, union_empty])

variable [Fintype ι] {K β : ℕ}

/-- The initial sets are the minimal changes at the base or one step away. -/
private noncomputable def initialSets (f : Finset ι → Bool) (Y : Finset ι) :=
  minChanges f Y ∪ (minChanges f Y).biUnion fun A => minChanges f (Y ∪ A)

private theorem initialSets_card (w : Witness 𝔽 f K) (Y : Finset ι) :
    (initialSets f Y).card < 2^(2*(K+1)) := by
  let S := minChanges f Y
  let T := fun A => minChanges f (Y ∪ A)
  have hY := minChanges_card w Y
  calc
    (S ∪ S.biUnion T).card ≤ S.card + (S.biUnion T).card := card_union_le _ _
    _ ≤ 2^K + (∑ A ∈ S, (T A).card) := Nat.add_le_add hY card_biUnion_le
    _ ≤ 2^K + (∑ _A ∈ S, 2^K) :=
      Nat.add_le_add_left (sum_le_sum fun A _ => minChanges_card w (Y ∪ A)) _
    _ = 2^K + S.card * 2^K := by rw [sum_const, smul_eq_mul]
    _ ≤ 2^K + 2^K * 2^K := Nat.add_le_add_left (Nat.mul_le_mul_right _ hY) _
    _ < 2^(2*(K+1)) := by
      have hp : 0 < 2^K := by positivity
      rw [two_mul, pow_add, pow_succ]
      nlinarith

/-- Removing heavily sampled bits leaves a family of changes whose loads
contradict the assumed lower bound. -/
private theorem heavy_bits (Y : Finset ι) (hl : Load f β) (hb : 0 < β)
    (t n : ℕ) (hn : 0 < n) (he : n = β*t)
    (L : Fin n → Finset ι) (hL : ∀ i, Minimal f Y (L i)) :
    ∃ C ∈ initialSets f Y, ∀ j ∈ C, t ≤ freq L j := by
  let Z := univ.filter fun j => t ≤ freq L j
  by_contra hno
  have preserve : ∀ X, minChanges f X ⊆ initialSets f Y → f (X ∪ Z) = f X := by
    intro X hX
    by_contra hx
    obtain ⟨C, hC, hc⟩ := exists_minimal_change hx
    exact hno ⟨C, hX (mem_minChanges.mpr hC), fun _ hj => (mem_filter.mp (hc hj)).2⟩
  have hch : ∀ i, Change f (Y ∪ Z) (L i \ Z) := by
    intro i
    have hmin : minChanges f (Y ∪ L i) ⊆ initialSets f Y := by
      intro C hC
      exact mem_union_right _ (mem_biUnion.mpr ⟨L i, mem_minChanges.mpr (hL i), hC⟩)
    refine ⟨disjoint_union_left.mpr
      ⟨disjoint_of_subset_right sdiff_subset (hL i).1.1, disjoint_sdiff⟩, ?_⟩
    rw [union_assoc, union_sdiff_self_eq_union, union_comm Z, ← union_assoc,
        preserve _ hmin, preserve Y subset_union_left]
    exact (hL i).1.2
  obtain ⟨j, hj⟩ := hl (Y ∪ Z) n (fun i => L i \ Z) hn hch
  by_cases hm : j ∈ Z
  · simp [hm] at hj
    omega
  · have hlow : freq L j < t := lt_of_not_ge fun h => hm (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hlt := Nat.mul_lt_mul_of_pos_left hlow hb
    rw [← he] at hlt
    exact hlt.not_ge (by simpa only [freq, mem_sdiff, hm, not_false_eq_true, and_true] using hj)

/-- Popular block lemma. When initial sets are detectable at cost two and
subtracting a minimal change costs one more, a nonempty detectable block
lies in the assigned change for at least a 1/(4β) fraction of the labels. -/
theorem popular (w : Witness 𝔽 f K) (hb : 0 < β) (hl : Load f β)
    (Y : Finset ι) (D : Finset (Finset ι)) (A : Finset ι → Finset ι)
    (hD : D.Nonempty) (hA : ∀ x ∈ D, Minimal f Y (A x))
    (P : ℕ → Finset ι → Prop)
    (hinit : ∀ C, Minimal f Y C → P 2 C)
    (hinit' : ∀ A C, Minimal f Y A → Minimal f (Y ∪ A) C → P 2 C)
    (hskip : ∀ n B, P n B → P (n+1) B)
    (hstep : ∀ n B, P n B → ∀ A, Minimal f Y A → P (n+1) (B \ A)) :
    ∃ B : Finset ι, B.Nonempty ∧ Disjoint Y B ∧ P (4*β*(K+1)+2) B ∧
      D.card ≤ 4*β*(D.filter fun x => B ⊆ A x).card := by
  let k := 4*β*(K+1)
  let S := initialSets f Y
  let Q := fun (n : ℕ) (B : Finset ι) => Disjoint Y B ∧ P n B
  have hQ : ∀ C ∈ S, C.Nonempty ∧ Q 2 C := by
    intro C hC
    rcases mem_union.mp hC with h | h
    · have hc := mem_minChanges.mp h
      exact ⟨change_nonempty hc.1, hc.1.1, hinit C hc⟩
    · obtain ⟨B, hB, h⟩ := mem_biUnion.mp h
      have hc := mem_minChanges.mp h
      exact ⟨change_nonempty hc.1, disjoint_of_subset_left subset_union_left hc.1.1,
        hinit' B C (mem_minChanges.mp hB) hc⟩
  have hQskip : ∀ n B, Q n B → Q (n+1) B :=
    fun n B h => ⟨h.1, hskip n B h.2⟩
  have hQstep : ∀ n B, Q n B → ∀ x ∈ D, Q (n+1) (B \ A x) :=
    fun n B h x hx => ⟨disjoint_of_subset_right sdiff_subset h.1,
      hstep n B h.2 _ (hA x hx)⟩
  by_contra hno
  have hrare : ∀ n ≤ k, ∀ B : Finset ι, B.Nonempty → Q (n+2) B →
      4*β * (D.filter fun x => B ⊆ A x).card ≤ D.card := by
    intro n hn B he h
    have hmono : Monotone (fun j => P j B) :=
      monotone_nat_of_le_succ fun i => hskip i B
    have hp : P (k+2) B := hmono (Nat.add_le_add_right hn 2) h.2
    exact le_of_not_gt fun hgt => hno ⟨B, he, h.1, hp, hgt.le⟩
  obtain ⟨L, E, v, hL, hE, hv⟩ :=
    steps D S A (4*β) k Q hD hQ hQskip hQstep hrare k le_rfl
  have hL' : ∀ i, Minimal f Y (L i) := by
    intro i
    obtain ⟨x, hx, hi⟩ := hL i
    rw [hi]
    exact hA x hx
  obtain ⟨C, hC, hheavy⟩ :=
    heavy_bits Y hl hb (4*(K+1)) k (by unfold k; positivity) (by unfold k; ring) L hL'
  obtain ⟨hs, ⟨j, hj⟩, _, hf⟩ := hE C hC
  have hhit : 4*(K+1) ≤ v C := (hf j hj) ▸ hheavy j (hs hj)
  have htotal : 2^(4*(K+1)) ≤ ∑ C ∈ S, 2^(v C) := calc
    _ ≤ 2^(v C) := Nat.pow_le_pow_right (by decide) hhit
    _ ≤ _ := single_le_sum (f := fun C => 2^(v C)) (fun _ _ => Nat.zero_le _) hC
  exact (growth β (K+1) hb S.card (initialSets_card w Y)).not_ge
    ((Nat.mul_le_mul_left ((4*β)^k) htotal).trans hv)

end RR
