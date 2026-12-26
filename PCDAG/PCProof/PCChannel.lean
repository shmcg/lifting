import PCProof.PCRecouple

/-! # The single-coordinate entropy inequality for finite channels -/

namespace PCAll.Channel
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

structure Law (q : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ q x
  total : ∑ x, q x = 1

def push (K : X → Y → ℝ) (r : X → ℝ) (y : Y) : ℝ := ∑ x, r x * K x y

/-- We only use this expression when the first law is supported on the second. -/
def kl (r q : X → ℝ) : ℝ := ∑ x, Removal.term (r x) (q x)

structure Contract (q : X → ℝ) (K : X → Y → ℝ) : Prop where
  ref : Law q
  kernel : ∀ x, Law (K x)
  bound : ∀ r, Law r → (∀ x, 0 < r x → 0 < q x) →
    4 * kl (push K r) (push K q) ≤ kl r q

end
end PCAll.Channel
