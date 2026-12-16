/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Graph
public import Lifting.AM.Bounded.SmoothWeights
public import Lifting.AM.Bounded.Sampler

@[expose] public section
noncomputable section
namespace UAM.Bounded
open scoped Classical

/-! # A stage of the descent

The tag records a public certificate that a candidate can only be active
on one side, provided no verification has succeeded. For an untagged
candidate, track its accumulated loss from proposals on its own side.
-/

structure State (n c r : ℕ) where
  A : W n → Cand c r → ℝ
  B : W n → Cand c r → ℝ
  tag : Cand c r → Option Bool
  ha : ∀ E J, 0 ≤ A E J
  hb : ∀ E J, 0 ≤ B E J

variable {n c k r b : ℕ} {τ : ℝ} {C : Family n c k}
  {χ : Cand c (r+r) → W n → ℝ} {D x y : W n}

def start (n c r : ℕ) : State n c r :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ => none, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

def advance (s : State n c r) (hχ : ∀ S E, 0 ≤ χ S E ∧ χ S E ≤ 1)
    (i j : Option (Cand c r)) : State n c r where
  A := upd s.A (aLoss χ i)
  B := upd s.B (bLoss χ j)
  tag := fun J => if touches i J then some true else if touches j J then some false else s.tag J
  ha := fun E J => add_nonneg (s.ha E J) (mul_nonneg (by norm_num) (aLoss_bound hχ i E J).1)
  hb := fun E J => add_nonneg (s.hb E J) (mul_nonneg (by norm_num) (bLoss_bound hχ j E J).1)

/-- Invariants after t updates, on the inputs for which search must succeed. -/
structure Valid (C : Family n c k) (b : ℕ) (τ : ℝ) (χ : Cand c (r+r) → W n → ℝ)
    (t : ℕ) (s : State n c r) (D x y : W n) : Prop where
  found : Found C x y
  accurate : Accurate C τ χ D x y
  drop : phi b τ D s.A s.B + (t:ℝ)*0.0065 ≤ (b:ℝ)+1
  left : ∀ J, active (C.A x) J → s.tag J = some true ∨
    (s.tag J = none ∧ smooth τ D (fun E => s.A E J) ≤ (t:ℝ)*0.0005)
  right : ∀ J, active (C.B y) J → s.tag J = some false ∨
    (s.tag J = none ∧ smooth τ D (fun E => s.B E J) ≤ (t:ℝ)*0.0005)

lemma valid_zero (ht : 0 < τ) (hu : τ ≤ 1/100) (hb : 1 ≤ b)
    (hc : Fintype.card (Cand c r) ≤ 2^b) (hf : Found C x y) (hg : Accurate C τ χ D x y) :
    Valid C b τ χ 0 (start n c r) D x y := by
  refine ⟨hf, hg, ?_, ?_, ?_⟩
  · simpa only [start, Nat.cast_zero, zero_mul, add_zero] using phi_zero ht hu hb hc D
  · intro J _
    exact Or.inr ⟨rfl, by simp [start, smooth_const]⟩
  · intro J _
    exact Or.inr ⟨rfl, by simp [start, smooth_const]⟩

variable {s : State n c r} {t : ℕ}

lemma time_limit (ht : 0 < τ) (hu : τ ≤ 1/100) (hb : 1 ≤ b)
    (v : Valid C b τ χ t s D x y) : t < 32000*b := by
  have h : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h' : (t:ℝ) < 32000*(b:ℝ) := by
    linarith only [v.drop, phi_lb ht hu b D s.A s.B, h]
  exact_mod_cast h'

lemma valid_step (ht : 0 < τ) (hu : τ ≤ 1/100) (hb : 1 ≤ b)
    (hχ : ∀ S E, 0 ≤ χ S E ∧ χ S E ≤ 1)
    (v : Valid C b τ χ t s D x y)
    {i j : Option (Cand c r)} (hi : live (C.A x) i) (hj : live (C.B y) j)
    (hn : ¬test (C.B y) i) (hm : ¬test (C.A x) j)
    (hd : 0.149 ≤ smooth τ D (point b s.A s.B (aLoss χ i)) +
      smooth τ D (point b s.A s.B (bLoss χ j))) :
    Valid C b τ χ (t+1) (advance s hχ i j) D x y := by
  refine ⟨v.found, v.accurate, ?_, ?_, ?_⟩
  · have hp := phi_drop ht hu hb D s.A s.B _ _ (aLoss_bound hχ i) (bLoss_bound hχ j) hd
    simp only [advance, Nat.cast_add, Nat.cast_one]
    linarith only [v.drop, hp]
  · intro J hJ
    have hj' : ¬touches j J := fun h => hm (test_touch hJ h)
    by_cases hi' : touches i J
    · exact Or.inl (by simp [advance, hi'])
    rcases v.left J hJ with h | ⟨h, h'⟩
    · exact Or.inl (by simp [advance, hi', hj', h])
    refine Or.inr ⟨by simp [advance, hi', hj', h], ?_⟩
    simp only [advance, upd, smooth_add, smooth_mul, Nat.cast_add, Nat.cast_one]
    linarith only [h', aLoss_small v.accurate hi hJ hi']
  · intro J hJ
    have hi' : ¬touches i J := fun h => hn (test_touch hJ h)
    by_cases hj' : touches j J
    · exact Or.inl (by simp [advance, hi', hj'])
    rcases v.right J hJ with h | ⟨h, h'⟩
    · exact Or.inl (by simp [advance, hi', hj', h])
    refine Or.inr ⟨by simp [advance, hi', hj', h], ?_⟩
    simp only [advance, upd, smooth_add, smooth_mul, Nat.cast_add, Nat.cast_one]
    linarith only [h', bLoss_small v.accurate hj hJ hj']

end UAM.Bounded
