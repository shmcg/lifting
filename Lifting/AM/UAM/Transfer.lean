/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Splice
public import Lifting.AM.UAM.Direct

/-!
# Planting one intersection in a split-dependent protocol

The factorization hypothesis is at the level of the full transcript.
Averaging over the other input bits preserves this property. Splicing
therefore works before any summation over the distinguished position.
-/

@[expose] public section

noncomputable section
namespace UAM

variable {n : ℕ} {Z : Type}
def diagP (P : W n → W n → W n → W n → Z → ℝ) (d x y : W n) := P d d x y

variable [Fintype Z]

def acceptAt (P : W n → W n → W n → W n → Z → ℝ) (e : Z → Bool)
    (d₁ d₂ D : W n) (t : Fin n) (a b : Bool) : ℝ :=
  ∑ z, if e z then law (P d₁) d₂ D t a b z else 0

private theorem transfer_at (P : W n → W n → W n → W n → Z → ℝ) (e : Z → Bool)
    (hp : ∀ d d' x y z, 0 ≤ P d d' x y z)
    (hs : ∀ d d' x y, ∑ z, P d d' x y z = 1)
    (hf : ∃ l r : W n → W n → Z → ℝ, ∀ d d' x y z, P d d' x y z = l d x z * r d' y z)
    (A B D : W n) (t : Fin n) :
    acceptAt P e A A D t false false ≤ acceptAt P e A B D t true true + 1/100 +
      1000 * (∑ z, tri (law (diagP P) A D t false false z)
                       (law (diagP P) B D t false false z)) +
      ((∑ z, |law (diagP P) A D t false false z - law (diagP P) A D t true false z|) +
       (∑ z, |law (diagP P) B D t false false z - law (diagP P) B D t false true z|)) := by
  obtain ⟨l, r, hf⟩ := hf
  let L (d d' : W n) (a b : Bool) := law (P d) d' D t a b
  have hL (d d' : W n) (a b : Bool) (z : Z) : 0 ≤ L d d' a b z :=
    avg_nonneg fun _ => avg_nonneg fun _ => hp _ _ _ _ _
  have sL (d d' : W n) (a b : Bool) : ∑ z, L d d' a b z = 1 := by
    unfold L law
    rw [← avg_sum]
    simp_rw [← avg_sum, hs, avg_const]
  have fL (d d' : W n) (a b : Bool) (z : Z) :
      L d d' a b z = avg (fun X => l d (site D X t a) z) *
        avg (fun Y => r d' (site (rev D) Y t b) z) := by
    unfold L law
    simp only [hf, avg_mul, avg_mul_right]
  exact splice (L A A false false) (L B B false false)
    (L A B false false) (L B A false false) (L A A true false) (L B B false true)
    (L A B true false) (L A B false true) (L A B true true) e
    (hL _ _ _ _) (hL _ _ _ _) (hL _ _ _ _) (hL _ _ _ _)
    (hL _ _ _ _) (hL _ _ _ _) (hL _ _ _ _)
    (sL _ _ _ _) (sL _ _ _ _) (sL _ _ _ _) (sL _ _ _ _)
    (by intro z; simp only [fL]; ring)
    (by intro z; simp only [fL]; ring)
    (by intro z; simp only [fL]; ring)
    (by intro z; simp only [fL]; ring)

theorem transfer [Nonempty Z] (P : W n → W n → W n → W n → Z → ℝ) (e : Z → Bool)
    (hp : ∀ d d' x y z, 0 ≤ P d d' x y z)
    (hs : ∀ d d' x y, ∑ z, P d d' x y z = 1)
    (hf : ∃ l r : W n → W n → Z → ℝ, ∀ d d' x y z, P d d' x y z = l d x z * r d' y z) :
    (∑ t, avg (fun D => acceptAt P e (pin D t true) (pin D t true) D t false false)) ≤
    (∑ t, avg (fun D => acceptAt P e (pin D t true) (pin D t false) D t true true)) +
      (n:ℝ)/20 +
      1000 * (∑ t, avg (fun D => ∑ z, tri (law (diagP P) (pin D t true) D t false false z)
        (law (diagP P) (pin D t false) D t false false z))) +
      40000 * (Real.log (Fintype.card Z)+1) := by
  have direct := law_direct (diagP P) (fun _ _ _ _ => hp _ _ _ _ _) (fun _ _ _ => hs _ _ _ _)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    avg_mono fun D => transfer_at P e hp hs hf (pin D t true) (pin D t false) D t
  simp only [avg_add, avg_const, avg_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at ht direct
  linarith only [ht,direct,Nat.cast_nonneg (α := ℝ) n]

end UAM
