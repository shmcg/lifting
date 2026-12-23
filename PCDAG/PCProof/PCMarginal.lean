import PCProof.PCDistribution
import PCProof.PCExceptions

/-! # Averaging the masked span estimate over all masks -/

namespace PCAll
open Finset
open scoped Classical
noncomputable section
variable {I Q X : Type} [Fintype I] [Fintype Q] [Fintype X]
  [DecidableEq I] [DecidableEq Q] (M : Sampler I Q X)

def Sampler.readAt (P : Finset (I × Q)) (x : X) :=
  readSet P (fun i => M.side.active x i = true) (M.side.addr x)

theorem Sampler.bound (bad : ∀ P : Finset (I × Q), Finset (Finset P))
    (good : X → Prop) (h : ∀ x, ¬good x → M.readAt (M.mask x) x ∈ bad (M.mask x)) :
    (∑ x, if good x then (0:ℝ) else M.side.p x) ≤
      ∑ P, weight Erase.rate univ P * ∑ T ∈ bad P, ∑ S, M.joint P T S := by
  let cost (x) := if good x then (0:ℝ) else M.side.p x
  change ∑ x, cost x ≤ _
  have maps : ∀ x ∈ (univ : Finset X), M.mask x ∈ univ := fun _ _ => mem_univ _
  rw [← sum_fiberwise_of_maps_to maps cost]
  apply sum_le_sum
  intro P _
  let d := univ.filter fun x => M.mask x = P
  have mp : ∀ x ∈ d, M.readAt P x ∈ univ := fun _ _ => mem_univ _
  change ∑ x ∈ d, cost x ≤ _
  rw [← sum_fiberwise_of_maps_to mp cost,
    mul_sum, show bad P = univ.filter (fun t => t ∈ bad P) by ext; simp, sum_filter]
  apply sum_le_sum
  intro T _
  by_cases ht : T ∈ bad P
  · rw [if_pos ht, ← M.marginal P T]
    unfold d
    rw [filter_filter]
    apply sum_le_sum
    intro x _
    unfold cost
    split
    · exact M.side.nonneg _
    · exact le_rfl
  · rw [if_neg ht]
    apply le_of_eq
    apply sum_eq_zero
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have eq : M.mask x = P := (mem_filter.mp hx).2
    apply if_pos
    by_contra g
    have hg := h x g
    rw [eq,he] at hg
    exact ht hg

def holeDensity (H : Finset (Pruning.Pair I Q)) (P : Finset (I × Q)) : ℝ :=
  ((univ.filter fun y : Table I Q => (P,y) ∈ H).card : ℝ) / Fintype.card (Table I Q)

theorem Sampler.estimate {s t : ℕ} (hst : s ≤ 2^t)
    (B : Fin s → Set (Table I Q)) (F : ∀ A : Set (Table I Q), Erase.Cover A (16*t))
    (good : X → Prop)
    (hb : ∀ P : Finset (I × Q), ∃ bad : Finset (Finset P),
      (∀ x, M.mask x = P → ¬good x → M.readAt P x ∈ bad) ∧
      (∑ T ∈ bad, ∑ S, M.joint P T S) ≤ (8:ℝ)^(16*t) *
        (2 * ((1/2 : ℝ)^(6*(16*t)+1) +
        holeDensity (Pruning.exceptions B (Pruning.cutsOf F)) P))) :
    (∑ x, if good x then (0:ℝ) else M.side.p x) ≤ error t := by
  choose bad hbad prob using hb
  let H := Pruning.exceptions B (Pruning.cutsOf F)
  have he : ∑ P, weight Erase.rate univ P * holeDensity H P ≤
      (2:ℝ)^t / 10^(16*t+1) := by
    have h := Pruning.exception_mass B F
    rw [Erase.sum_right] at h
    exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hst) (by positivity))
  refine (M.bound bad good (fun x => hbad _ x rfl)).trans ?_
  refine (sum_le_sum (s := univ) (fun P _ =>
    mul_le_mul_of_nonneg_left (prob P) (Erase.weight_pos P).le)).trans ?_
  let a := (1/2:ℝ)^(6*(16*t)+1)
  let b := 2 * (8:ℝ)^(16*t)
  calc
    _ = ∑ P, b * (weight Erase.rate univ P * a + weight Erase.rate univ P * holeDensity H P) := by
      apply sum_congr rfl
      intro P _
      unfold a b H
      ring
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,← sum_mul,Erase.weight_total,one_mul]
      unfold error
      apply mul_le_mul_of_nonneg_left _ (by unfold b; positivity)
      unfold a
      rw [one_div_pow]
      exact add_le_add le_rfl he

end
end PCAll
