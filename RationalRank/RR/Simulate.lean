import RR.Labels
import RR.Potential
import RR.Tree

/-! Compiling the two potentials into an AND decision tree. -/
namespace RR
open Finset
variable {𝔽 : Type} [Field 𝔽] {ι : Type} [DecidableEq ι] [Fintype ι] {f : Finset ι → Bool}
  {Y : Finset ι} {Ω : Finset (Finset ι)} {b K β : ℕ}

private theorem scores (w : Witness 𝔽 f K) (hb : PackBound f b) (hy : ∀ X ∈ Ω, Y ⊆ X)
    (hn : ¬ ∃ c, ∀ X ∈ Ω, f X = c) : Nonempty ((c : Bool) → Score f Y Ω K b c) := by
  classical
  refine ⟨fun c => Classical.choice ?_⟩
  have hex : ∃ X ∈ Ω, Y ⊆ X ∧ f X = c := by
    by_contra he
    exact hn ⟨!c, fun X hX => Bool.eq_not_of_ne (fun h => he ⟨X,hX,hy X hX,h⟩)⟩
  obtain ⟨t, ht⟩ := top_exists hb hex
  have ht' : t ≤ b := by
    obtain ⟨U,T,_,_,_,_,A,ha,hp⟩ := ht.1
    exact hb U t A (fun i => (ha i).1) hp
  obtain ⟨D, hd, hsmall⟩ := small_cover w ht
  let fam := univ.filter (Covers f Y Ω c t)
  have hm (C) : C ∈ fam ↔ Covers f Y Ω c t C := by simp [fam]
  obtain ⟨C,hc,hbest⟩ := exists_min_image fam card ⟨D,(hm D).mpr hd⟩
  refine ⟨⟨t,C,ht,ht',(hm C).mp hc,fun E hE => hbest E ((hm E).mpr hE),?_⟩⟩
  apply (hbest D ((hm D).mpr hd)).trans
  exact hsmall.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.succ_le_succ ht')))

private def State (w : Witness 𝔽 f K) (b β : ℕ) (Φ : ℕ → ℕ) (a l : ℕ)
    (Ω : Finset (Finset ι)) : Prop :=
  (∃ c, ∀ X ∈ Ω, f X = c) ∨
    ∃ (Y : Finset ι) (s : (c : Bool) → Score f Y Ω K b c),
      (∀ X ∈ Ω, Y ⊆ X) ∧ Φ (s false).weight + Φ (s true).weight ≤ a ∧
      yesCost w (queryFactors K β) Y ≤ l

/-- A dimension-free simulation from packing and load bounds. -/
theorem simulate (w : Witness 𝔽 f K) (hb : PackBound f b) (hβ : 0 < β) (hl : Load f β) :
    Cslib.AndDecisionTree.complexity (fun x : ι → Bool => f (Cslib.BitString.supportEquiv x)) ≤
      depthBound K b β := by
  classical
  obtain ⟨Φ,hmono,hmax,hdec⟩ := decay β (phaseLog K b) hβ
  apply compile f (State w b β Φ) (noBudget K b β) (yesBudget K β)
  · intro a l Ω h
    rcases h with h | ⟨Y,s,hy,ha,hl'⟩
    · exact Or.inl h
    let c := !(f Y)
    have hc : c ≠ f Y := by simp [c]
    obtain ⟨Q,hq,hd,hm,hp⟩ := (s c).query w hβ hl hc
    have hlt := yesCost_lt hm hq hd
    have hcpos := hdec _ 0 (s c).weight_pos (by
      rw [mul_zero, zero_add]
      exact Nat.le_mul_of_pos_left _ (by omega))
    have hap : 0 < a := by
      cases he : c <;> rw [he] at hcpos <;> omega
    refine Or.inr ⟨Q,hap,by omega,?_,?_⟩
    · let Δ := Ω.filter fun x => ¬ Q ⊆ x
      by_cases hΔ : ∃ c, ∀ X ∈ Δ, f X = c
      · exact Or.inl hΔ
      have hsub : Δ ⊆ Ω := filter_subset _ _
      have hy' : ∀ X ∈ Δ, Y ⊆ X := fun X hX => hy X (hsub hX)
      obtain ⟨s'⟩ := scores w hb hy' hΔ
      refine Or.inr ⟨Y,s',hy',?_,yesCost_le w _ _⟩
      have hle (j) := hmono ((s j).mono (s' j) Subset.rfl hsub)
      have hstrict := hdec _ _ (s c).weight_pos
        ((s c).progress (s' c) hβ Q Subset.rfl hsub (fun _ hx => (mem_filter.mp hx).2) hp)
      have h0 := hle false
      have h1 := hle true
      cases he : c <;> rw [he] at hstrict <;> omega
    · let Δ := Ω.filter fun x => Q ⊆ x
      by_cases hΔ : ∃ c, ∀ X ∈ Δ, f X = c
      · exact Or.inl hΔ
      have hsub : Δ ⊆ Ω := filter_subset _ _
      have hy' : ∀ X ∈ Δ, Y ∪ Q ⊆ X :=
        fun X hX => union_subset (hy X (hsub hX)) (mem_filter.mp hX).2
      obtain ⟨s'⟩ := scores w hb hy' hΔ
      have hle (j) := hmono ((s j).mono (s' j) subset_union_left hsub)
      exact Or.inr ⟨Y ∪ Q,s',hy',(Nat.add_le_add (hle false) (hle true)).trans ha,by omega⟩
  · by_cases h : ∃ c, ∀ X ∈ (univ : Finset (Finset ι)), f X = c
    · exact Or.inl h
    obtain ⟨s⟩ := scores w hb (fun X _ => empty_subset X) h
    have hle (j) := (hmono (s j).weight_le).trans hmax
    refine Or.inr ⟨∅,s,fun X _ => empty_subset X,?_,yesCost_le w _ _⟩
    rw [noBudget, two_mul]
    exact Nat.add_le_add (hle false) (hle true)

end RR
