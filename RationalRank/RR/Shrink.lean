import RR.Overlap

/-!
# Counting all subsets of Fourier supports

Choose a maximal nonzero support above every member of the downward closure.
Inserting a fixed bit into those members whose chosen supports contain it
has fibers of size at most two. Restriction to zero removes every member
containing the bit.
-/

namespace RR
open Cslib Cslib.BitString Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {U V : (ι → Bool) → ℝ} {d : ℕ}

/-- All subsets of supports with nonzero Fourier coefficient. -/
noncomputable def shadow (V : (ι → Bool) → ℝ) : Finset (Finset ι) := by
  classical
  exact univ.filter fun S => ∃ T, S ⊆ T ∧ fourierCoeff V T ≠ 0

@[simp] theorem mem_shadow {S : Finset ι} :
    S ∈ shadow V ↔ ∃ T, S ⊆ T ∧ fourierCoeff V T ≠ 0 := by
  classical simp [shadow]

theorem shadow_pos (hne : ∃ y, V y ≠ 0) : 0 < (shadow V).card := by
  obtain ⟨y, hy⟩ := hne
  have hex : ∃ T, fourierCoeff V T ≠ 0 := by
    by_contra! hz
    exact hy ((apply_eq_fourierCoeff_empty_of_maximal (fun T _ => hz T) y).trans (hz ∅))
  obtain ⟨T, hT⟩ := hex
  exact card_pos.mpr ⟨T, mem_shadow.mpr ⟨T, Subset.rfl, hT⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A set of size at most d can be encoded by a list of d optional elements. -/
private theorem encode_small {S : Finset ι} (hs : #S ≤ d) :
    ∃ g : Fin d → Option ι, ∀ i, i ∈ S ↔ ∃ j, g j = some i := by
  have h : Fintype.card S ≤ Fintype.card (Fin d) := by simpa using hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let f := fun a : S => some a.val
  let z := fun _ : Fin d => (none : Option ι)
  refine ⟨Function.extend e f z, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · exact ⟨e ⟨i, hi⟩, e.injective.extend_apply f z _⟩
  · rintro ⟨j, hj⟩
    by_cases h : ∃ a, e a = j
    · obtain ⟨a, rfl⟩ := h
      rw [e.injective.extend_apply] at hj
      exact Option.some.inj hj ▸ a.property
    · rw [Function.extend_apply' f z j h] at hj
      contradiction

theorem shadow_le (hV : V ∈ lowDegree ℝ ι d) :
    (shadow V).card ≤ (Fintype.card ι + 1)^d := by
  have hsmall (S : shadow V) : S.val.card ≤ d := by
    obtain ⟨T, hs, ht⟩ := mem_shadow.mp S.property
    exact (card_le_card hs).trans (le_of_not_gt fun h => ht
      (fourierCoeff_eq_zero_of_mem_lowDegree hV h))
  choose g hg using fun S => encode_small (hsmall S)
  have hi : Function.Injective g := by
    intro S T h
    apply Subtype.ext
    ext i
    rw [hg, hg, h]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_option, Fintype.card_fin] using Fintype.card_le_of_injective g hi

/-- Every member of the shadow lies below an inclusion-maximal support. -/
private theorem extend_maximal (S : shadow V) :
    ∃ A, S.val ⊆ A ∧ fourierCoeff V A ≠ 0 ∧
      ∀ T, A ⊂ T → fourierCoeff V T = 0 := by
  classical
  let F := univ.filter fun T => S.val ⊆ T ∧ fourierCoeff V T ≠ 0
  obtain ⟨B, hB⟩ := mem_shadow.mp S.property
  obtain ⟨A, hA, hmax⟩ :=
    exists_max_image F card ⟨B, mem_filter.mpr ⟨mem_univ _, hB⟩⟩
  obtain ⟨hs, ha⟩ := (mem_filter.mp hA).2
  refine ⟨A, hs, ha, fun T ht => ?_⟩
  by_contra hne
  exact (card_lt_card ht).not_ge
    (hmax T (mem_filter.mpr ⟨mem_univ _, hs.trans ht.1, hne⟩))

/-- Restriction cannot create a new subset of a nonzero support. -/
private theorem shadow_restrict (V : (ι → Bool) → ℝ) (j : ι) :
    shadow (fun x => V (({j} : Finset ι).piecewise (fun _ => false) x)) ⊆
      (shadow V).filter fun S => j ∉ S := by
  intro S hS
  obtain ⟨T, hs, ht⟩ := mem_shadow.mp hS
  simp_rw [← piecewise_compl ({j} : Finset ι), fourierCoeff_piecewise] at ht
  obtain ⟨A, hA, ha⟩ := exists_ne_zero_of_sum_ne_zero ht
  have he := (mem_filter.mp hA).2
  have hsub : T ⊆ A := he ▸ inter_subset_left
  have hsub' : T ⊆ ({j} : Finset ι)ᶜ := he ▸ inter_subset_right
  refine mem_filter.mpr ⟨mem_shadow.mpr ⟨A, hs.trans hsub, left_ne_zero_of_mul ha⟩, ?_⟩
  exact fun hj => mem_compl.mp (hsub' (hs hj)) (mem_singleton_self j)

/-- Keep one bit of side information to undo insertion. -/
private theorem insert_bound (A : shadow V → Finset ι)
    (hsub : ∀ s, s.val ⊆ A s) (hn : ∀ s, fourierCoeff V (A s) ≠ 0) (j : ι) :
    (univ.filter fun s => j ∈ A s).card ≤
      2 * ((shadow V).filter fun S => j ∈ S).card := by
  let g := fun s : shadow V => (decide (j ∈ s.val), insert j s.val)
  let T := (shadow V).filter fun S => j ∈ S
  have he : 2 * T.card = ((univ : Finset Bool) ×ˢ T).card := by simp
  rw [he]
  apply card_le_card_of_injOn g
  · intro s hs
    have hi := (mem_filter.mp hs).2
    have hmem : insert j s.val ∈ shadow V :=
      mem_shadow.mpr ⟨A s, insert_subset hi (hsub s), hn s⟩
    exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨hmem, mem_insert_self _ _⟩⟩
  · intro a _ b _ hab
    have hd : decide (j ∈ a.val) = decide (j ∈ b.val) := congrArg Prod.fst hab
    have hi : insert j a.val = insert j b.val := congrArg Prod.snd hab
    apply Subtype.ext
    ext i
    by_cases h : i = j
    · subst i
      simpa using hd
    · simpa [h] using (show i ∈ insert j a.val ↔ i ∈ insert j b.val by rw [hi])

/-- Some fixed bit is present in at least a 1/(64d²) fraction of the
downward closure. Setting it to zero removes at least this fraction. -/
theorem shrink (hU : U ∈ lowDegree ℝ ι d)
    (hd : ∀ x, U x * V x = 0) (h0 : U (fun _ => false) ≠ 0)
    (hne : ∃ y, V y ≠ 0) :
    ∃ j : ι, let V' := fun x => V (({j} : Finset ι).piecewise (fun _ => false) x)
             64*d^2*(shadow V').card + (shadow V).card ≤ 64*d^2*(shadow V).card := by
  choose A hsub hm using fun s : shadow V => extend_maximal s
  let freq := fun i => (univ.filter fun s => i ∈ A s).card
  obtain ⟨S, hS⟩ := card_pos.mp (shadow_pos hne)
  let s : shadow V := ⟨S, hS⟩
  have hnon : (A s).Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro hempty
    have hh := hm s
    rw [hempty] at hh
    have hz : V (fun _ => false) = 0 := (mul_eq_zero.mp (hd _)).resolve_left h0
    exact hh.1 ((apply_eq_fourierCoeff_empty_of_maximal hh.2 _).symm.trans hz)
  obtain ⟨i, hi⟩ := hnon
  obtain ⟨j, _, hmax⟩ := exists_max_image univ freq ⟨i, mem_univ _⟩
  have hpos : 0 < freq j :=
    (card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hi⟩⟩ : 0 < freq i).trans_le
      (hmax i (mem_univ i))
  have hfreq := overlap hU hd h0 A hm hpos (fun i => hmax i (mem_univ _))
  rw [Fintype.card_coe] at hfreq
  have hcount : (shadow V).card ≤ 64*d^2*((shadow V).filter fun S => j ∈ S).card := by
    calc
      _ ≤ 32*d^2*freq j := hfreq
      _ ≤ 32*d^2*(2*((shadow V).filter fun S => j ∈ S).card) :=
        Nat.mul_le_mul_left _ (insert_bound A hsub (fun s => (hm s).1) j)
      _ = _ := by ring
  refine ⟨j, ?_⟩
  let V' := fun x => V (({j} : Finset ι).piecewise (fun _ => false) x)
  have hadd : (shadow V').card + ((shadow V).filter fun S => j ∈ S).card ≤
      (shadow V).card := by
    rw [add_comm]
    exact (Nat.add_le_add_left (card_le_card (shadow_restrict V j)) _).trans_eq
      (card_filter_add_card_filter_not (fun S => j ∈ S))
  exact (Nat.add_le_add_left hcount _).trans
    (by rw [← mul_add]; exact Nat.mul_le_mul_left _ hadd)

end RR
