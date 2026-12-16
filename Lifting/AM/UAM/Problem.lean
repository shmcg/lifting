/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Average
public import Lifting.AM.UAM.Model

/-!
# Public-coin unambiguous covers of disjointness

A tape has one rectangle per c-bit label, with overlapping rectangles
allowed at every intersecting input. Only a single intersection is needed
for soundness. The distribution over tapes can use arbitrary real weights.
-/

@[expose] public section

noncomputable section
namespace UAM

variable {n c : ℕ}

/-- The inputs agree on a one at exactly one coordinate. -/
def oneCommon (x y : W n) : Prop :=
  ∃! t, x t = true ∧ y t = true

/-- Boolean acceptance, embedded in the reals for taking expectations. -/
def hit (C : Cover n c) (x y : W n) : ℝ :=
  if ∃ i, C.A x i = true ∧ C.B y i = true then 1 else 0

/-- An arbitrary finite distribution on unambiguous covers satisfying
the two pointwise error bounds of the unique-intersection promise. -/
structure Protocol (n c : ℕ) (Ω : Type) [Fintype Ω] where
  cover : Ω → Cover n c
  weight : Ω → ℝ
  nonneg : ∀ r, 0 ≤ weight r
  total : ∑ r, weight r = 1
  yes : ∀ x y, apart x y → (2:ℝ)/3 ≤ ∑ r, weight r * hit (cover r) x y
  no : ∀ x y, oneCommon x y → (∑ r, weight r * hit (cover r) x y) ≤ (1:ℝ)/3

lemma site_disjoint (D X Y : W n) (t : Fin n) :
    apart (site D X t false) (site (rev D) Y t false) := by
  intro i h
  by_cases e : i = t
  · subst i; simp [site, pin] at h
  · simp only [site, pin, Function.update_of_ne e, gate, Bool.and_eq_true] at h
    simp [site, pin, Function.update_of_ne e, gate, rev, h.1]

lemma site_one (D X Y : W n) (t : Fin n) :
    oneCommon (site D X t true) (site (rev D) Y t true) := by
  refine ⟨t, by simp [site, pin], ?_⟩
  intro i hi
  by_contra h
  simp [site, pin, Function.update_of_ne h, gate, rev] at hi
  simpa [hi.1.1] using hi.2.1

/-- Product averaging over the inputs before overriding position t. -/
def mass (C : Cover n c) (D : W n) (t : Fin n) (a : Bool) : ℝ :=
  avg fun X => avg fun Y => hit C (site D X t a) (site (rev D) Y t a)

def totalMass (C : Cover n c) (a : Bool) : ℝ :=
  ∑ t : Fin n, avg fun D => mass C D t a

variable {Ω : Type} [Fintype Ω]

theorem mass_exchange (P : Protocol n c Ω) (a : Bool) :
    (∑ r, P.weight r * totalMass (P.cover r) a) =
    ∑ t : Fin n, avg (fun D => avg (fun X => avg (fun Y =>
        ∑ r, P.weight r * hit (P.cover r) (site D X t a) (site (rev D) Y t a)))) := by
  simp only [totalMass, mass, Finset.mul_sum, avg_sum, avg_mul]
  rw [Finset.sum_comm]

theorem totalMass_yes (P : Protocol n c Ω) :
    (n : ℝ) * (2/3) ≤ ∑ r, P.weight r * totalMass (P.cover r) false := by
  rw [mass_exchange]
  have h : (n : ℝ) * (2/3) = ∑ _ : Fin n, avg (fun _ : W n =>
      avg (fun _ : W n => avg (fun _ : W n => (2:ℝ)/3))) := by simp [avg_const]
  rw [h]
  exact Finset.sum_le_sum (fun t _ => avg_mono fun D => avg_mono fun X => avg_mono fun Y =>
    P.yes _ _ (site_disjoint D X Y t))

theorem totalMass_no (P : Protocol n c Ω) :
    (∑ r, P.weight r * totalMass (P.cover r) true) ≤ (n : ℝ) * (1/3) := by
  rw [mass_exchange]
  have h : (n : ℝ) * (1/3) = ∑ _ : Fin n, avg (fun _ : W n =>
      avg (fun _ : W n => avg (fun _ : W n => (1:ℝ)/3))) := by simp [avg_const]
  rw [h]
  exact Finset.sum_le_sum (fun t _ => avg_mono fun D => avg_mono fun X => avg_mono fun Y =>
    P.no _ _ (site_one D X Y t))

end UAM
