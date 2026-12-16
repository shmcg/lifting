/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Graph
public import Lifting.AM.Bounded.Sampler
public import Lifting.AM.Bounded.Weights
public import Lifting.AM.Bounded.SmoothDefs

/-!
# Proposal scores and the dummy action

Inactive candidates have score −1 and the dummy has score 0.15. Within
0.001 of the best score, a candidate must be active and pay at least
0.149. Choosing the dummy bounds every active score by 0.151.
-/

@[expose] public noncomputable section
namespace UAM.Bounded
open scoped Classical

variable {n c r b : ℕ} {τ : ℝ}

def menu (b : ℕ) (a : W n → Lab c → Bool) (A B : W n → Cand c r → ℝ)
    (loss : Option (Cand c r) → W n → Cand c r → ℝ)
    (x : W n) (i : Option (Cand c r)) (E : W n) : ℝ :=
  match i with
  | none => 0.15
  | some S => if active (a x) S then point b A B (loss i) E else -1

lemma menu_bound (b : ℕ) (a : W n → Lab c → Bool) (A B : W n → Cand c r → ℝ)
    (loss : Option (Cand c r) → W n → Cand c r → ℝ)
    (hl : ∀ i E j, 0 ≤ loss i E j ∧ loss i E j ≤ 1)
    (x : W n) (i : Option (Cand c r)) (E : W n) :
    -1 ≤ menu b a A B loss x i E ∧ menu b a A B loss x i E ≤ 1 := by
  cases i with
  | none => norm_num [menu]
  | some S =>
    have h := wtScore_bound b (A E) (B E) (loss (some S) E) (hl (some S) E)
    simp only [menu, point]
    split
    · exact ⟨le_trans (by norm_num) h.1, h.2⟩
    · norm_num

variable {a : W n → Lab c → Bool} {A B : W n → Cand c r → ℝ}
  {loss : Option (Cand c r) → W n → Cand c r → ℝ}
  {d x : W n} {i : Option (Cand c r)}

private lemma menu_some {J : Cand c r} (ha : active (a x) J) :
    menu b a A B loss x (some J) = point b A B (loss (some J)) := by
  funext E
  simp only [menu, ite_eq_left ha]

private lemma menu_none :
    menu b a A B loss x none = fun _ => (0.15:ℝ) := rfl

lemma menu_live (h : Near τ (menu b a A B loss) d x i) : live (a x) i := by
  rintro S rfl
  by_contra hn
  have hh := h none
  have he : menu b a A B loss x (some S) = fun _ => (-1:ℝ) := by
    funext E
    simp only [menu, ite_eq_right hn]
  rw [menu_none, he, smooth_const, smooth_const] at hh
  norm_num at hh

lemma menu_pick (ht : 0 < τ) (hu : τ ≤ 1/100)
    (hl : ∀ i E j, 0 ≤ loss i E j ∧ loss i E j ≤ 1)
    (h : Near τ (menu b a A B loss) d x i) :
    0 ≤ smooth τ d (point b A B (loss i)) ∧
      (i ≠ none → 0.149 ≤ smooth τ d (point b A B (loss i))) := by
  constructor
  · exact (smooth_bound ht.le (by linarith only [hu]) d _ (fun E =>
      wtScore_bound b (A E) (B E) (loss i E) (hl i E))).1
  · intro hi
    cases i with
    | none => exact (hi rfl).elim
    | some S =>
      have hh := h none
      have ha := menu_live h S rfl
      rw [menu_none, menu_some ha, smooth_const] at hh
      linarith only [hh]

lemma menu_stop (h : Near τ (menu b a A B loss) d x none)
    {J : Cand c r} (ha : active (a x) J) :
    smooth τ d (point b A B (loss (some J))) ≤ 0.151 := by
  have hh := h (some J)
  rw [menu_none, menu_some ha, smooth_const] at hh
  linarith only [hh]

end UAM.Bounded
