/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Stage
public import Lifting.AM.Bounded.Initial
public import Lifting.AM.Bounded.Budget
public import Lifting.AM.Bounded.Perfect

@[expose] public section
noncomputable section
namespace UAM.Bounded
open scoped Classical

/-!
# A communication lower bound for bounded multiplicity on disjoint pairs

The induction halves the size of candidates at each stage. At size one,
an accurate orientation precludes a common label. The starting size is a
power of two strictly greater than the permitted number of witnesses.
-/

variable {n c k : ℕ} {τ : ℝ}

private lemma budget_nonneg (c h : ℕ) (ht : 0 < τ) : 0 ≤ budget c h τ := by
  have h1 : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have h2 : ((2:ℝ)^h)^3 ≤ ((2:ℝ)^h)^9 := pow_le_pow_right₀ h1 (by decide)
  unfold budget
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h2))
    (by positivity)) ht.le

private theorem singleton (C : Family n c k) (τ : ℝ) : Search C 1 τ 0 0 0 := by
  intro χ _
  apply reject
  rintro d x y ⟨⟨i, hi, hi'⟩, hg⟩
  let J : Cand c 1 := ⟨{i}, by simp⟩
  have ha : active (C.A x) J := by simpa [active, J] using hi
  have hb : active (C.B y) J := by simpa [active, J] using hi'
  linarith only [hg.1 J ha, hg.2 J hb]

/-- Starting from an arbitrary accurate orientation at size 2^h,
construct a stable, perfectly sound search for an original label. -/
theorem descent (C : Family n c k) (h : ℕ) (ht : 0 < τ) (hu : τ ≤ 1/100) :
    Search C (2^h) τ (eps h) (budget c h τ) (budget c h τ) := by
  induction h generalizing τ with
  | zero =>
    simpa only [pow_zero, eps_zero, budget_zero] using singleton C τ
  | succ h ih =>
    have ht' : 0 < τ/512 := by positivity
    have hp := budget_nonneg c h ht'
    have hb : 1 ≤ 2^h * (c+1) := Nat.mul_pos (by positivity) (by omega)
    have step := stage C ht hu hb (cand_card c (2^h)) (eps_bounds h).1 hp hp
      (ih ht' (by linarith only [ht,hu]))
    have hcost := step_bounds c h ht hu
    rw [pow_succ, Nat.mul_two]
    intro χ hχ
    exact (step χ hχ).weaken (fun _ _ _ h => h) hcost.1 hcost.2.1 hcost.2.2

theorem from_multiplicity (C : Family n c k) {h : ℕ} (hr : k < 2^h)
    (ht : 0 < τ) (hu : τ ≤ 1 / (10000 * ((↑(2^h : ℕ) : ℝ) * ((c:ℝ)+1)))) :
    Usable C (budget c h τ) (budget c h τ) := by
  have hm : (1:ℝ) ≤ ↑(2^h : ℕ) := by exact_mod_cast (show 1 ≤ 2^h from Nat.one_le_pow h 2 (by decide))
  have hτ : τ ≤ 1/100 := by
    apply hu.trans
    apply one_div_le_one_div_of_le (by norm_num)
    have h1 := one_le_mul_of_one_le_of_one_le hm (show (1:ℝ) ≤ (c:ℝ)+1 by simp)
    linarith only [h1]
  let χ := initChi C (2^h)
  refine ⟨fun d x y => Found C x y ∧ Accurate C τ χ d x y,
    (descent C h ht hτ χ (initChi_bound C _)).weaken
      (fun _ _ _ h => h) (eps_bounds h).2 le_rfl le_rfl, ?_⟩
  intro D
  refine le_trans ?_ (initial C hr ht hu D)
  apply avg_mono
  intro X
  apply avg_mono
  intro Y
  by_cases a : Accurate C τ χ D (gate D X) (gate (rev D) Y)
  · simp [χ] at a ⊢
    simp [a]
  · unfold χ at a
    rw [ite_eq_right a]
    split <;> norm_num

variable {Ω : Type} [Fintype Ω]

/-- Bounded ambiguity on the yes side alone suffices. Every public tape
may have arbitrarily many accepting labels at intersecting inputs. -/
theorem lower_bound (hk : 1 ≤ k) (P : Protocol n c k Ω) :
    n ≤ 10^35 * (c+1)^4 * k^10 := by
  obtain ⟨h, hr, hle⟩ := dyadic hk
  apply finish n c k h hk hle
  dsimp only
  exact transfer_bound P fun C => from_multiplicity C hr (by positivity) le_rfl

/-- The same bound at perfect completeness and soundness one half. -/
theorem perfect_lower_bound (hk : 1 ≤ k)
    (C : Ω → Family n c k) (μ : Ω → ℝ)
    (hn : ∀ r, 0 ≤ μ r) (hm : ∑ r, μ r = 1)
    (hy : ∀ x y, apart x y → 1 ≤ ∑ r, μ r * hit (C r) x y)
    (hs : ∀ x y, oneCommon x y → (∑ r, μ r * hit (C r) x y) ≤ 1/2) :
    n ≤ 10^35 * (c+1)^4 * k^10 := by
  obtain ⟨P⟩ := thin C μ hn hm hy hs
  exact lower_bound hk P

end UAM.Bounded
