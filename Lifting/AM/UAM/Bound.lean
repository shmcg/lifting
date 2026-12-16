/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.SearchLaw
public import Lifting.AM.UAM.Complete
public import Lifting.AM.UAM.Reliability
public import Lifting.AM.UAM.Stability
public import Lifting.AM.UAM.Transfer
public import Lifting.AM.UAM.Size

/-! # Deterministic cover bound

All estimates in this module are for one fixed public tape. In particular,
there is no change to the order of quantifiers in the unambiguity condition.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace UAM

variable {n c : ℕ} (C : Cover n c)

theorem accept_lower (D x y : W n) :
    hit C x y - (1/100 + if good C D x y then 0 else 1) ≤ accept C D D x y := by
  have ha := accept_nonneg C D D x y
  unfold hit
  split
  · rename_i hw
    obtain ⟨w, hw, hw'⟩ := hw
    split
    · rename_i hg
      unfold accept search
      rw [prob_accept]
      exact le_trans (by norm_num : (1:ℝ) - (1/100 + 0) ≤ 99/100)
        (complete C D x y w hg hw hw')
    · linarith
  · split <;> linarith

theorem acceptAt_eq (d d' D : W n) (t : Fin n) (a b : Bool) :
    acceptAt (search C) event d d' D t a b =
      avg (fun X => avg (fun Y => accept C d d' (site D X t a) (site (rev D) Y t b))) := by
  simp only [acceptAt, law, accept, avg_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : event z = true <;> simp [h, avg_const]

theorem miss_pinned (D : W n) (t : Fin n) :
    avg (fun X => avg fun Y =>
      if good C (pin D t true) (site D X t false) (site (rev D) Y t false)
      then (0:ℝ) else 1) ≤ 2 * (1/1000) := by
  have h := Channel.pin_avg t false (fun X => avg fun Y =>
      if good C (pin D t true) (gate (pin D t true) X) (gate (rev (pin D t true)) Y)
      then (0:ℝ) else 1)
    (fun _ => avg_nonneg fun _ => ite_nonneg le_rfl zero_le_one)
  have h' := h.trans (mul_le_mul_of_nonneg_left (reliability C (pin D t true)) (by norm_num))
  simpa only [Channel.pin_on, Channel.rev_update, Bool.not_true, Channel.pin_off] using h'

theorem zero_site (D : W n) (t : Fin n) :
    mass C D t false - 1/50 ≤
      acceptAt (search C) event (pin D t true) (pin D t true) D t false false := by
  rw [acceptAt_eq]
  have h := avg_mono (fun X => avg_mono fun Y =>
    accept_lower C (pin D t true) (site D X t false) (site (rev D) Y t false))
  simp only [avg_sub, avg_add, avg_const] at h
  unfold mass
  linarith only [h, miss_pinned C D t]

theorem one_site (D : W n) (t : Fin n) :
    acceptAt (search C) event (pin D t true) (pin D t false) D t true true ≤
      mass C D t true := by
  rw [acceptAt_eq]
  exact avg_mono fun _ => avg_mono fun _ => accept_le_hit C _ _ _ _

/-- The sensitivity accumulated along all adaptive rounds is quartic in c+1. -/
theorem search_energy :
    energy (diagP (search C)) ≤ 8 * (4 * (rounds c : ℝ) * (10^14 * ((c:ℝ)+1)^3)) := by
  apply energy_bound _ (fun d x y z => search_nonneg C d d x y z)
  intro x y
  obtain ⟨G, h0, h1, h2⟩ := tree_bound (jointK (score C) (C.A x) (C.B y))
    (jointF (score C) (C.A x) (C.B y)) (10^14 * ((c:ℝ)+1)^3) (rounds c)
    (jointK_nonneg _ _ _) (jointK_sum _ _ _) (jointF_nonneg _ _ _)
    (jointF_sum _ _ _ (score_bound C)) (jointK_tri _ _ _)
  refine ⟨G, h0, h1, ?_⟩
  intro D t
  unfold search
  rw [prob_tri]
  exact h2 D t

/-- A one-sided estimate on the advantage of each individual cover. -/
theorem cover_bound :
    totalMass C false - (n:ℝ)*(1/50) ≤ totalMass C true + (n:ℝ)/20 +
      1000 * (8 * (4 * (rounds c : ℝ) * (10^14 * ((c:ℝ)+1)^3))) +
      40000 * (Real.log (Fintype.card (Out c)) + 1) := by
  have h0 := Finset.sum_le_sum (s := Finset.univ) fun t _ => avg_mono fun D => zero_site C D t
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun t _ => avg_mono fun D => one_site C D t
  simp only [avg_sub, avg_const, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
  have ht := transfer (search C) event (search_nonneg C) (search_sum C) (search_factor C)
  have he := search_energy C
  unfold energy at he
  unfold totalMass
  linarith only [h0,h1,ht,he]

end UAM
