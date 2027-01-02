module

public import Lifting.Balanced.Smooth.Iteration
public import Lifting.Balanced.Smooth.Switch

@[expose] public section

namespace SmoothLift.Branch
set_option linter.concreteInstances false
variable [sys : System]
open Matrix
open scoped MatrixOrder
noncomputable section

variable {α r : Type} [Fintype r] [DecidableEq r]
abbrev Space (α r : Type) := α → Matrix r r ℝ

/-- A single branching attempt with m+1 restarts. K a transports
matrices from time a to the common terminal time 1/2. Good raw kept
asserts existence of a synchronized frame with Gram kept and with
next tail controlled by raw. -/
structure Attempt (m : ℕ) (K : ℝ → Space α r →ₗ[ℝ] Space α r)
    (Good : Space α r → Space α r → Prop)
    (a M : ℝ) (P : Space α r) where
  t : Fin (m+1) → ℝ
  Q : Fin (m+1) → Space α r
  cap : Fin (m+1) → ℝ
  raw : Space α r
  kept : Space α r
  time_lo : ∀ i, a ≤ t i
  time_hi : ∀ i, t i < 1/2
  time_zero : t 0 - a ≤ 1 / (32 * 2^m)
  time_succ : ∀ i : Fin m, t i.succ - a ≤ 2^(i.val+2) / (32 * 2^m)
  cap_nonneg : ∀ i, 0 ≤ cap i
  Q_nonneg : ∀ i, 0 ≤ Q i
  Q_cap : ∀ i, Q i ≤ cap i • (1 : Space α r)
  cap_zero : cap 0 ≤ M / 4
  cap_succ : ∀ i : Fin m, cap i.succ ≤ Tree.discard i.val * M
  mass_succ : ∀ i : Fin m, K (t i.succ) (Q i.succ) ≤ Tree.discard i.val • K a P
  conserve : raw + ∑ i, K (t i) (Q i) = K a P
  good : Good raw kept
  kept_nonneg : 0 ≤ kept
  kept_le : kept ≤ raw
  sync : raw - kept ≤ Real.exp (-32 * 2^m) • K a P


open Switch

/-- A single success at the common time 1/2, before and after its last cut. -/
def Synced {n : ℕ} (m : ℕ) (raw kept : Space (W n) r) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (V : W n → Matrix J r ℝ) (b : ℝ),
   1/16 ≤ 1/2 - b ∧ 1/4 ≤ b ∧ Kmat b (1/2) (gram V) = raw ∧
   gram (cut b (1/2) (20*2048*Real.exp 10*2^m) V) = kept
end
end SmoothLift.Branch
