/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.State
public import Lifting.AM.Bounded.Menu
public import Lifting.AM.Bounded.Restore

@[expose] public section
noncomputable section
namespace UAM.Bounded
open scoped Classical

/-! # Halving the candidate size after a double pass -/

variable {n c k r b : ℕ} {τ : ℝ} {C : Family n c k}
  {χ : Cand c (r+r) → W n → ℝ} {D x y : W n}
  {s : State n c r} {t : ℕ}

def smaller (b : ℕ) (τ : ℝ) (χ : Cand c (r+r) → W n → ℝ) (s : State n c r)
    (J : Cand c r) : W n → ℝ :=
  match s.tag J with
  | some true => fun _ => 1
  | some false => fun _ => 0
  | none => restore τ (mid b s.A s.B (edge χ J) J)

lemma smaller_bound (b : ℕ) (τ : ℝ) (χ : Cand c (r+r) → W n → ℝ) (s : State n c r)
    (J : Cand c r) (E : W n) :
    0 ≤ smaller b τ χ s J E ∧ smaller b τ χ s J E ≤ 1 := by
  rcases h : s.tag J with _ | (_|_)
  · simpa only [smaller, h] using restore_bound τ (mid b s.A s.B (edge χ J) J) E
  · norm_num [smaller, h]
  · norm_num [smaller, h]

theorem at_stop (ht : 0 < τ) (hu : τ ≤ 1/100) (hb : 1 ≤ b)
    (hχ : ∀ S E, 0 ≤ χ S E ∧ χ S E ≤ 1)
    (v : Valid C b τ χ t s D x y)
    (ha : Near τ (menu b C.A s.A s.B (aLoss χ)) D x none)
    (hb' : Near τ (menu b C.B s.A s.B (bLoss χ)) D y none) :
    Accurate C (τ/512) (smaller b τ χ s) D x y := by
  have htime : (t:ℝ) < 32000*(b:ℝ) := by exact_mod_cast time_limit ht hu hb v
  have limit : (t:ℝ)*0.0005 ≤ 16*(b:ℝ) := by linarith only [htime]
  have bounded (J : Cand c r) := mid_bound hb s.A s.B (edge χ J) J
    (fun E => s.ha E J) (fun E => s.hb E J) (edge_bound hχ J)
  constructor
  · intro J hJ
    rcases v.left J hJ with h | ⟨h, h'⟩
    · norm_num [smaller, h, smooth_const]
    simp only [smaller, h]
    exact restore_high ht hu (bounded J) (mid_high ht hu hb D s.A s.B (edge χ J) J
      (fun E => s.ha E J) (fun E => s.hb E J) (edge_bound hχ J)
      (menu_stop ha hJ) (h'.trans limit))
  · intro J hJ
    rcases v.right J hJ with h | ⟨h, h'⟩
    · norm_num [smaller, h, smooth_const]
    simp only [smaller, h]
    exact restore_low ht hu (bounded J) (mid_low ht hu hb D s.A s.B (edge χ J) J
      (fun E => s.ha E J) (fun E => s.hb E J) (edge_bound hχ J)
      (menu_stop hb' hJ) (h'.trans limit))

lemma at_update (ht : 0 < τ) (hu : τ ≤ 1/100) (hb : 1 ≤ b)
    (hχ : ∀ S E, 0 ≤ χ S E ∧ χ S E ≤ 1)
    {i j : Option (Cand c r)} (hn : ¬(i = none ∧ j = none))
    (v : Valid C b τ χ t s D x y)
    (ha : Near τ (menu b C.A s.A s.B (aLoss χ)) D x i)
    (hb' : Near τ (menu b C.B s.A s.B (bLoss χ)) D y j)
    (hi : ¬(live (C.A x) i ∧ test (C.B y) i))
    (hj : ¬(test (C.A x) j ∧ live (C.B y) j)) :
    Valid C b τ χ (t+1) (advance s hχ i j) D x y := by
  refine valid_step ht hu hb hχ v (menu_live ha) (menu_live hb')
    (fun h => hi ⟨menu_live ha, h⟩) (fun h => hj ⟨h, menu_live hb'⟩) ?_
  have a := menu_pick ht hu (aLoss_bound hχ) ha
  have b' := menu_pick ht hu (bLoss_bound hχ) hb'
  by_cases h : i = none
  · exact (b'.2 fun h' => hn ⟨h, h'⟩).trans (le_add_of_nonneg_left a.1)
  · exact (a.2 h).trans (le_add_of_nonneg_right b'.1)

end UAM.Bounded
