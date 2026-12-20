import RR.Rank
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import Mathlib.Data.Fintype.Powerset

/-!
# Simultaneous recovery on a sensitive restriction

A row is marked when it is the inclusion minimum of the support of some vector in
the space of masked columns. Such vectors are independent, so a counting
argument finds a set and all its immediate predecessors unmarked.
-/

open Finset Module

namespace RR

variable {ι : Type} [Fintype ι] [DecidableEq ι] {h : Finset ι → Bool} {K m : ℕ}

/-- The singleton block on the opposite colour is diagonal of full rank. -/
theorem card_le_of_flip (W : Witness ℝ h K) (hflip : ∀ i, h {i} ≠ h ∅) :
    Fintype.card ι ≤ 2 ^ K := by
  classical
  let M := W.M (!(h ∅))
  let e : ι → Finset ι := fun i => {i}
  let v := fun i => M (e i) (e i)
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    apply (W.spec _ _ _).mpr
    simp only [e, inter_self]
    exact Bool.eq_not_of_ne (hflip i)
  have heq : M.submatrix e e = Matrix.diagonal v := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply]
    split
    · subst j; rfl
    · rename_i hij
      by_contra hne
      have h' := (W.spec _ _ _).mp hne
      have hempty : e i ∩ e j = ∅ := by
        ext a
        simp [e]
        exact fun ha => by subst a; exact hij
      rw [hempty] at h'
      exact (Bool.eq_not_iff.mp h') rfl
  have hb := (M.rank_submatrix_le e e).trans (W.bound _)
  rw [heq, Matrix.rank_diagonal] at hb
  exact (Fintype.card_le_of_injective (fun i => (⟨i, hv i⟩ : {i // v i ≠ 0}))
    (fun _ _ hij => congrArg Subtype.val hij)).trans hb

namespace Recovery

private theorem choose_double {n j : ℕ} (hj : 4 * (j + 1) ≤ n) :
    2 * n.choose j ≤ n.choose (j + 1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
  rw [Nat.choose_succ_right_eq]
  calc
    _ = n.choose j * (2 * (j + 1)) := by rw [Nat.succ_eq_add_one]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem choose_step {n j r : ℕ} (hj : 4 * (j + r) ≤ n) :
    2 ^ r * n.choose j ≤ n.choose (j + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (choose_double hj)

private def masks (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :=
  (range (r + 1)).biUnion fun i => powersetCard i (univ : Finset ι)

private theorem mem_masks {S : Finset ι} {r : ℕ} (hS : S.card ≤ r) : S ∈ masks ι r :=
  mem_biUnion.mpr ⟨S.card, mem_range.mpr (by omega), mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩

private theorem card_masks {r : ℕ} (hr : 4 * r ≤ Fintype.card ι) :
    (masks ι r).card ≤ (Fintype.card ι + 1) * (Fintype.card ι).choose r := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j ∈ range (r + 1), (Fintype.card ι).choose r := by
      refine sum_le_sum fun j hj => ?_
      rw [card_powersetCard, card_univ]
      have hj' := mem_range.mp hj
      have hstep := choose_step (n := Fintype.card ι) (j := j) (r := r-j) (by omega)
      rw [Nat.add_sub_of_le (by omega)] at hstep
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans hstep
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, card_range]
      exact Nat.mul_le_mul_right _ (by omega)

/-- The binomial coefficients at least double at each step up to layer m.
The resulting factor of 2^d pays for the two ranks, the number of layers,
and at most n+1 sets forbidden by each marked row. -/
private theorem budget {n d : ℕ} (hn : n ≤ 2^K) (hm : 4*m ≤ n)
    (hd : d ≤ m) (hd' : 3*K+4 ≤ d) :
    (n + 1) * ((n + 1) * n.choose (m - d) * (2^K + 2^K)) < n.choose m := by
  have h1 : n + 1 ≤ 2 ^ (K+1) := by
    have : 0 < 2 ^ K := by positivity
    rw [pow_succ]; omega
  have h2 : 2^K + 2^K = 2^(K+1) := by rw [pow_succ]; omega
  have h3 := choose_step (j := m-d) (r := d) (n := n) (by omega)
  rw [Nat.sub_add_cancel hd] at h3
  rw [h2]
  apply lt_of_lt_of_le _ h3
  calc
    _ ≤ 2^(K+1) * ((2^(K+1)) * n.choose (m-d) * 2^(K+1)) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1))
    _ = 2^((K+1)+(K+1)+(K+1)) * n.choose (m-d) := by rw [pow_add, pow_add]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega))
      (Nat.choose_pos (by omega))

abbrev Row (ι : Type) := Finset ι → ℝ

omit [DecidableEq ι] in
private theorem sup_bound (U V : Submodule ℝ (Row ι)) :
    finrank ℝ (U ⊔ V : Submodule ℝ (Row ι)) ≤ finrank ℝ U + finrank ℝ V := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

private def Marked (T : Submodule ℝ (Row ι)) (E : Finset ι) : Prop :=
  ∃ v ∈ T, v E ≠ 0 ∧ ∀ X, v X ≠ 0 → E ⊆ X

omit [DecidableEq ι] in
/-- The supports need only have an inclusion minimum. There is no need
to choose a total order refining inclusion. -/
private theorem mark_bound (T : Submodule ℝ (Row ι)) (s : Finset (Finset ι))
    (hs : ∀ E ∈ s, Marked T E) : s.card ≤ finrank ℝ T := by
  classical
  have h' : ∀ i : s, Marked T i := fun i => hs i i.property
  unfold Marked at h'
  choose v hmem hv hv' using h'
  rw [← Fintype.card_coe]
  refine triangular_card T (fun i : s => i.val.card) (fun i => i.val) v hmem hv ?_
  intro i j hij hc
  by_contra hne
  exact hij (Subtype.ext (eq_of_subset_of_card_le (hv' j _ hne) hc).symm)

private theorem find_set (T : Submodule ℝ (Row ι))
    (hb : (Fintype.card ι + 1) * finrank ℝ T < (Fintype.card ι).choose m) :
    ∃ A : Finset ι, A.card = m ∧ ¬Marked T A ∧ ∀ i ∈ A, ¬Marked T (A.erase i) := by
  classical
  let s := univ.filter (Marked T)
  have hs : s.card ≤ finrank ℝ T := mark_bound T s (fun _ he => (mem_filter.mp he).2)
  let t := (s ×ˢ (univ : Finset ι)).image fun p => insert p.2 p.1
  have ht : t.card ≤ s.card * Fintype.card ι := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ]
  have hlt : (s ∪ t).card < (powersetCard m (univ : Finset ι)).card := by
    rw [card_powersetCard, card_univ]
    refine lt_of_le_of_lt (card_union_le _ _) (lt_of_le_of_lt ?_ hb)
    calc
      _ ≤ s.card + s.card * Fintype.card ι := Nat.add_le_add_left ht _
      _ = (Fintype.card ι + 1) * s.card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs
  obtain ⟨A, hA, hst⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨A, (mem_powersetCard.mp hA).2, fun h => hst (mem_union_left _
    (mem_filter.mpr ⟨mem_univ _, h⟩)), ?_⟩
  intro i hi hi'
  exact hst (mem_union_right _ (mem_image.mpr ⟨(A.erase i, i),
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩, mem_univ _⟩, insert_erase hi⟩))

/-- A functional killing a fixed space and missing a finite set outside it.
At each step only finitely many choices of the coefficient are forbidden. -/
private theorem avoid {V : Type} [AddCommGroup V] [Module ℝ V]
    (T : Submodule ℝ V) (s : Finset V) (hs : ∀ v ∈ s, v ∉ T) :
    ∃ L : V →ₗ[ℝ] ℝ, T ≤ L.ker ∧ ∀ v ∈ s, L v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨f, hf, hf'⟩ := ih fun v hv => hs v (mem_insert_of_mem hv)
    obtain ⟨g, hga, hg⟩ := Submodule.exists_le_ker_of_notMem (hs a (mem_insert_self _ _))
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      ((insert a s).image fun v => -(f v) / g v)
    refine ⟨f + t • g, ?_, ?_⟩
    · intro x hx
      simp [LinearMap.mem_ker, LinearMap.mem_ker.mp (hf hx), LinearMap.mem_ker.mp (hg hx)]
    · intro v hv hz
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hz
      by_cases hgv : g v = 0
      · rcases mem_insert.mp hv with rfl | hv
        · exact hga hgv
        · exact hf' _ hv (by simpa [hgv] using hz)
      · exact ht (mem_image.mpr ⟨v, hv, ((eq_div_iff hgv).mpr
          (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz))).symm⟩)

private noncomputable def mask (S : Finset ι) : Row ι :=
  fun X => if S ⊆ X then 1 else 0

private noncomputable def columns (W : Witness ℝ h K) (c : Bool) :=
  (W.M c).submatrix (fun X => Xᶜ) id

private theorem columns_spec (W : Witness ℝ h K) (c : Bool) (A X : Finset ι) :
    (columns W c).col A X ≠ 0 ↔ h (A \ X) = c := by
  rw [sdiff_eq_inter_compl, inter_comm]
  exact W.spec c Xᶜ A

/-- Mask both column spaces by every monomial of degree at most m-d. -/
private theorem masked_space (W : Witness ℝ h K) (m d : ℕ) :
    ∃ T : Submodule ℝ (Row ι),
      finrank ℝ T ≤ (masks ι (m-d)).card * (2^K + 2^K) ∧
      ∀ c A S, S.card ≤ m-d → mask S * (columns W c).col A ∈ T := by
  let s := masks ι (m-d)
  let U := Submodule.span ℝ (Set.range (fun S : s => mask S.val))
  let V := fun c => Submodule.span ℝ (Set.range (columns W c).col)
  have hU : finrank ℝ U ≤ s.card := by
    simpa only [Fintype.card_coe] using!
      (finrank_range_le_card (R := ℝ) (fun S : s => mask S.val))
  have hV : ∀ c, finrank ℝ (V c) ≤ 2^K := by
    intro c
    unfold V
    rw [Matrix.finrank_span_range_col]
    exact ((W.M c).rank_submatrix_le _ _).trans (W.bound _)
  refine ⟨pairSpace U (V false ⊔ V true), ?_, ?_⟩
  · exact (pairSpace_dim _ _).trans (Nat.mul_le_mul hU
      ((sup_bound _ _).trans (Nat.add_le_add (hV _) (hV _))))
  · intro c A S hS
    have hv : (columns W c).col A ∈ V c := Submodule.subset_span ⟨A, rfl⟩
    apply mul_mem_pairSpace
    · exact Submodule.subset_span ⟨⟨S, mem_masks hS⟩, rfl⟩
    · cases c
      · exact Submodule.mem_sup_left hv
      · exact Submodule.mem_sup_right hv

omit [Fintype ι] [DecidableEq ι] in
private theorem embed {A : Finset ι} (ha : A.card = m) :
    ∃ e : Fin m ↪ ι, univ.map e = A := by
  let f := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans ha)).symm
  refine ⟨f.toEmbedding.trans (Function.Embedding.subtype (· ∈ A)), ?_⟩
  ext j
  rw [mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact (f i).property
  · intro hj
    exact ⟨f.symm ⟨j, hj⟩, mem_univ _, congrArg Subtype.val (f.apply_symm_apply _)⟩

open Cslib.BitString

/-- The vector to which the annihilating functional is applied.
On Boolean inputs the product selects exactly rows X with A \ X = supp z,
where A is the range of the embedding e. -/
private noncomputable def bracket (e : Fin m ↪ ι) (v : Row ι)
    (z : Cslib.BitString m) : Row ι := fun X =>
  (∏ i, ((if e i ∈ X then (1 : ℝ) else 0) - bitVal ℝ (z i))) * v X

omit [Fintype ι] in
private theorem mask_eval (e : Fin m ↪ ι) (S : Finset (Fin m)) (X : Finset ι) :
    (∏ i ∈ S, if e i ∈ X then (1 : ℝ) else 0) = mask (S.map e) X := by
  have he : (∀ i ∈ S, e i ∈ X) ↔ S.map e ⊆ X := by
    constructor
    · intro ha x hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact ha i hi
    · exact fun hx i hi => hx (mem_map.mpr ⟨i, hi, rfl⟩)
  rw [prod_boole]
  simp only [mask, he]

omit [Fintype ι] in
private theorem expand (e : Fin m ↪ ι) (v : Row ι) (z : Cslib.BitString m) :
    bracket e v z =
      ∑ S : Finset (Fin m),
        ((-1 : ℝ) ^ (univ \ S).card * monomial ℝ (univ \ S) z) • (mask (S.map e) * v) := by
  ext X
  simp only [bracket, sub_eq_add_neg]
  rw [prod_add, powerset_univ, sum_mul, Finset.sum_apply]
  refine sum_congr rfl ?_
  intro S _
  rw [mask_eval, prod_neg, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  unfold monomial
  ring

omit [Fintype ι] in
/-- In the expansion every term combines a monomial in z with a mask
of complementary degree. The functional kills all masks of degree ≤ m-d. -/
private theorem degree {d : ℕ} (e : Fin m ↪ ι) (v : Row ι) (L : Row ι →ₗ[ℝ] ℝ)
    (hL : ∀ S : Finset ι, S.card ≤ m-d → L (mask S * v) = 0) :
    (fun z => L (bracket e v z)) ∈ lowDegree ℝ (Fin m) d := by
  have heq : (fun z => L (bracket e v z)) =
      ∑ S : Finset (Fin m), ((-1 : ℝ) ^ (univ \ S).card *
        L (mask (S.map e) * v)) • monomial ℝ (univ \ S) := by
    ext z
    simp only [expand, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [heq]
  apply Submodule.sum_mem
  intro S _
  by_cases hs : (univ \ S).card ≤ d
  · exact Submodule.smul_mem _ _ (monomial_mem_lowDegree hs)
  · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hs
    rw [hL (S.map e) (by rw [card_map]; omega), mul_zero, zero_smul]
    exact Submodule.zero_mem _

private def input (e : Fin m ↪ ι) (z : Cslib.BitString m) : Finset ι :=
  (univ.filter fun i => z i = true).map e

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_input (e : Fin m ↪ ι) (z : Cslib.BitString m) (i : Fin m) :
    e i ∈ input e z ↔ z i = true := by
  simp [input]

omit [Fintype ι] in
private theorem selection (e : Fin m ↪ ι) (z : Cslib.BitString m) (X : Finset ι) :
    (∏ i, ((if e i ∈ X then (1 : ℝ) else 0) - bitVal ℝ (z i))) ≠ 0 ↔
      (univ.map e) \ X = input e z := by
  have hc : ∀ i, ((if e i ∈ X then (1 : ℝ) else 0) - bitVal ℝ (z i)) ≠ 0 ↔
      (e i ∉ X ↔ z i = true) := by
    intro i
    by_cases h : e i ∈ X <;> cases hz : z i <;> simp [h]
  simp only [prod_ne_zero_iff, hc, mem_univ, forall_const]
  have hs : input e z ⊆ univ.map e := map_subset_map.mpr (filter_subset _ _)
  constructor
  · intro h
    ext j
    by_cases hj : j ∈ univ.map e
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      rw [mem_sdiff, and_iff_right hj, mem_input, h]
    · simp [hj, show j ∉ input e z from fun hj' => hj (hs hj')]
  · intro h i
    have hi : e i ∈ univ.map e := mem_map.mpr ⟨i, mem_univ _, rfl⟩
    rw [← mem_input e z i, ← h, mem_sdiff, and_iff_right hi]

private theorem bracket_spec (W : Witness ℝ h K) (c : Bool)
    (e : Fin m ↪ ι) (z : Cslib.BitString m) (X : Finset ι) :
    bracket e ((columns W c).col (univ.map e)) z X ≠ 0 ↔
      (univ.map e) \ X = input e z ∧ h (input e z) = c := by
  unfold bracket
  rw [mul_ne_zero_iff, selection, columns_spec]
  exact and_congr_right fun h => by rw [h]

private theorem outside (W : Witness ℝ h K) (c : Bool)
    (e : Fin m ↪ ι) (z : Cslib.BitString m) (T : Submodule ℝ (Row ι))
    (hc : h (input e z) = c) (hm : ¬Marked T ((univ.map e) \ input e z)) :
    bracket e ((columns W c).col (univ.map e)) z ∉ T := by
  intro hv
  apply hm
  refine ⟨_, hv, (bracket_spec _ _ _ _ _).mpr
    ⟨Finset.sdiff_sdiff_eq_self (map_subset_map.mpr (filter_subset _ _)), hc⟩, ?_⟩
  intro X hx j hj
  have hj' := mem_sdiff.mp hj
  have heq := ((bracket_spec _ _ _ _ _).mp hx).1
  by_contra hne
  exact hj'.2 (heq ▸ mem_sdiff.mpr ⟨hj'.1, hne⟩)

/-- Simultaneous nonvanishing at the origin and the singletons. -/
private theorem activate (W : Witness ℝ h K) (hflip : ∀ i, h {i} ≠ h ∅)
    (e : Fin m ↪ ι) (T : Submodule ℝ (Row ι))
    (ha : ¬Marked T (univ.map e))
    (he : ∀ i ∈ univ.map e, ¬Marked T ((univ.map e).erase i)) :
    ∃ L : Row ι →ₗ[ℝ] ℝ, T ≤ L.ker ∧
      L (bracket e ((columns W (h ∅)).col (univ.map e)) (fun _ => false)) ≠ 0 ∧
      ∀ i, L (bracket e ((columns W (!(h ∅))).col (univ.map e))
        (fun j => decide (j = i))) ≠ 0 := by
  classical
  let u := bracket e ((columns W (h ∅)).col (univ.map e)) (fun _ => false)
  let v := fun i => bracket e ((columns W (!(h ∅))).col (univ.map e))
    (fun j => decide (j = i))
  have hu : u ∉ T := by
    exact outside _ _ _ _ _ (by simp [input]) (by simpa [input] using ha)
  have hv (i : Fin m) : v i ∉ T := by
    have hi : input e (fun j => decide (j = i)) = {e i} := by
      simp [input, filter_eq']
    apply outside
    · rw [hi]
      exact Bool.eq_not_of_ne (hflip (e i))
    · rw [hi, sdiff_singleton_eq_erase]
      exact he (e i) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  have hs : ∀ w ∈ insert u (univ.image v), w ∉ T := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hu
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hw
      exact hv i
  obtain ⟨L, hL, hn⟩ := avoid T _ hs
  exact ⟨L, hL, hn _ (mem_insert_self _ _), fun i => hn _ (mem_insert_of_mem
    (mem_image.mpr ⟨i, mem_univ _, rfl⟩))⟩

private theorem disjoint (W : Witness ℝ h K) (e : Fin m ↪ ι) (L : Row ι →ₗ[ℝ] ℝ)
    (z : Cslib.BitString m) :
    L (bracket e ((columns W (h ∅)).col (univ.map e)) z) *
    L (bracket e ((columns W (!(h ∅))).col (univ.map e)) z) = 0 := by
  have hz (c : Bool) (hc : h (input e z) ≠ c) :
      L (bracket e ((columns W c).col (univ.map e)) z) = 0 := by
    have heq : bracket e ((columns W c).col (univ.map e)) z = 0 := by
      ext X
      by_contra hx
      exact hc (((bracket_spec _ _ _ _ _).mp hx).2)
    rw [heq, map_zero]
  by_cases he : h (input e z) = h ∅
  · rw [hz (!(h ∅)) (by rw [he]; simp), mul_zero]
  · rw [hz _ he, zero_mul]

end Recovery

open Recovery Cslib.BitString in
/-- Recover a disjoint low-degree pair from two support-rank witnesses on the
intersection lift of a function sensitive at every singleton. -/
theorem recover (W : Witness ℝ h K) (hflip : ∀ i, h {i} ≠ h ∅)
    (hm : 4 * m ≤ Fintype.card ι) (hd : 4*K + 8 ≤ m) :
    ∃ U V : Cslib.BitString m → ℝ,
      U ∈ lowDegree ℝ (Fin m) (4*K+8) ∧
      V ∈ lowDegree ℝ (Fin m) (4*K+8) ∧
      (∀ x, U x * V x = 0) ∧ U (fun _ => false) ≠ 0 ∧
      ∀ i : Fin m, V (fun j => decide (j = i)) ≠ 0 := by
  obtain ⟨T, ht, ht'⟩ := masked_space W m (4*K+8)
  have hb : (Fintype.card ι + 1) * finrank ℝ T < (Fintype.card ι).choose m := by
    apply lt_of_le_of_lt _ (budget (card_le_of_flip W hflip) hm hd (by omega))
    exact Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_right _ (card_masks (by omega))))
  obtain ⟨A, ha, ha', he⟩ := find_set T hb
  obtain ⟨e, rfl⟩ := embed ha
  obtain ⟨L, hL, h0, h1⟩ := activate W hflip e T ha' he
  let P := fun c z => L (bracket e ((columns W c).col (univ.map e)) z)
  have hp (c) : P c ∈ lowDegree ℝ (Fin m) (4*K+8) :=
    degree e _ L (fun S hS => LinearMap.mem_ker.mp (hL (ht' c _ S hS)))
  exact ⟨P (h ∅), P (!(h ∅)), hp _, hp _, Recovery.disjoint W e L, h0, h1⟩

end RR
