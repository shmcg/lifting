/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Protocol
public import Lifting.AM.Bounded.Family
public import Lifting.AM.UAM.Stability
public import Lifting.AM.UAM.Problem

/-!
# From stable search to a communication lower bound

A search can fail on a small exceptional set under each split. Pinning
the distinguished coordinate to zero at most doubles that probability.
On the planted input the two splits differ, but soundness still certifies
a genuine rectangle. The transcript comparison then bounds the advantage
of a single public tape. Finally we average over arbitrary tape weights.
-/

@[expose] public section
noncomputable section
namespace UAM.Bounded
open scoped Classical

variable {n c k : ℕ}

/-- A successful search with bounded energy and transcript size outside a
small set of accepted inputs on each split. -/
def Usable (C : Family n c k) (B L : ℝ) : Prop :=
  ∃ H : W n → W n → W n → Prop, Solves H (Found C) (1/1000) B L ∧
    ∀ D, avg (fun X => avg (fun Y =>
      if Found C (gate D X) (gate (rev D) Y) ∧ ¬H D (gate D X) (gate (rev D) Y)
      then (1:ℝ) else 0)) ≤ 1/1000

def hit (C : Family n c k) (x y : W n) : ℝ := if Found C x y then 1 else 0

/-- Public-coin AM with at most k labels accepting a disjoint input per tape.
Soundness is required only on pairs with exactly one common coordinate. -/
structure Protocol (n c k : ℕ) (Ω : Type) [Fintype Ω] where
  cover : Ω → Family n c k
  weight : Ω → ℝ
  nonneg : ∀ r, 0 ≤ weight r
  total : ∑ r, weight r = 1
  yes : ∀ x y, apart x y → (2:ℝ)/3 ≤ ∑ r, weight r * hit (cover r) x y
  no : ∀ x y, oneCommon x y → (∑ r, weight r * hit (cover r) x y) ≤ (1:ℝ)/3

def mass (C : Family n c k) (D : W n) (t : Fin n) (a : Bool) : ℝ :=
  avg fun X => avg fun Y => hit C (site D X t a) (site (rev D) Y t a)

def totalMass (C : Family n c k) (a : Bool) : ℝ :=
  ∑ t : Fin n, avg fun D => mass C D t a

section Tape
variable {C : Family n c k} {H : W n → W n → W n → Prop} {B L : ℝ}
  {Z : Type} [Fintype Z] {P : W n → W n → W n → W n → Z → ℝ} {e : Z → Bool}

private lemma accepted_lower (hs : Spec H (Found C) (1/1000) B L P e) (D x y : W n) :
    hit C x y - (1/1000 + if Found C x y ∧ ¬H D x y then 1 else 0) ≤
      ∑ z, if e z then P D D x y z else 0 := by
  have hn : 0 ≤ ∑ z, if e z then P D D x y z else 0 :=
    Finset.sum_nonneg fun z _ => ite_nonneg (hs.nonneg D D x y z) le_rfl
  by_cases hf : Found C x y
  · by_cases hh : H D x y
    · have hadd :
          (∑ z, if e z then P D D x y z else 0) + (∑ z, if e z then 0 else P D D x y z) = 1 := by
        rw [← Finset.sum_add_distrib, ← hs.total D D x y]
        apply Finset.sum_congr rfl
        intro z _
        split <;> simp
      simp only [hit, hf, hh, not_true_eq_false, and_false, ite_true, ite_false]
      linarith only [hadd, hs.complete D x y hh]
    · simp [hit, hf, hh]
      linarith
  · simp [hit, hf]
    linarith

private lemma accepted_upper (hs : Spec H (Found C) (1/1000) B L P e) (d d' x y : W n) :
    (∑ z, if e z then P d d' x y z else 0) ≤ hit C x y := by
  unfold hit
  split
  · rw [← hs.total d d' x y]
    apply Finset.sum_le_sum
    intro z _
    split
    · exact le_rfl
    · exact hs.nonneg d d' x y z
  · rename_i hf
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro z _
    split
    · exact hs.sound _ _ _ _ _ hf ‹_›
    · rfl

private lemma acceptance (P : W n → W n → W n → W n → Z → ℝ) (e : Z → Bool)
    (d d' D : W n) (t : Fin n) (a b : Bool) :
    acceptAt P e d d' D t a b = avg (fun X => avg (fun Y =>
      ∑ z, if e z then P d d' (site D X t a) (site (rev D) Y t b) z else 0)) := by
  simp only [acceptAt, law, avg_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : e z = true <;> simp [h, avg_const]

private lemma neutral_accept (hs : Spec H (Found C) (1/1000) B L P e)
    (hr : ∀ D, avg (fun X => avg (fun Y =>
      if Found C (gate D X) (gate (rev D) Y) ∧ ¬H D (gate D X) (gate (rev D) Y)
      then (1:ℝ) else 0)) ≤ 1/1000) (D : W n) (t : Fin n) :
    mass C D t false - 3/1000 ≤ acceptAt P e (pin D t true) (pin D t true) D t false false := by
  have hp := Channel.pin_avg t false (fun X => avg fun Y =>
      if Found C (gate (pin D t true) X) (gate (rev (pin D t true)) Y) ∧
         ¬H (pin D t true) (gate (pin D t true) X) (gate (rev (pin D t true)) Y)
      then (1:ℝ) else 0)
    (fun _ => avg_nonneg fun _ => ite_nonneg zero_le_one le_rfl)
  have h' := hp.trans (mul_le_mul_of_nonneg_left (hr (pin D t true)) (by norm_num))
  simp only [Channel.pin_on, Channel.rev_update, Bool.not_true, Channel.pin_off] at h'
  rw [acceptance]
  have h := avg_mono (fun X => avg_mono fun Y =>
    accepted_lower hs (pin D t true) (site D X t false) (site (rev D) Y t false))
  simp only [avg_sub, avg_add, avg_const] at h
  unfold mass
  linarith only [h, h']

private lemma planted_accept (hs : Spec H (Found C) (1/1000) B L P e)
    (D : W n) (t : Fin n) :
    acceptAt P e (pin D t true) (pin D t false) D t true true ≤ mass C D t true := by
  rw [acceptance]
  exact avg_mono fun _ => avg_mono fun _ => accepted_upper hs _ _ _ _

private lemma spec_energy (hs : Spec H (Found C) (1/1000) B L P e) :
    energy (diagP P) ≤ 8 * B := by
  apply energy_bound _ (fun d x y z => hs.nonneg d d x y z)
  intro x y
  obtain ⟨G, h0, h1, h2⟩ := hs.stable x y
  refine ⟨G, h0, h1, ?_⟩
  intro D t
  have tz : tri 1 1 = 0 := by simp [tri]
  simpa only [tz, one_mul, zero_add] using h2 D t 1 1 zero_le_one zero_le_one

/-- A one-sided estimate for each family, independent of its tape weight. -/
theorem family_bound (h : Usable C B L) :
    totalMass C false - (n:ℝ)*(3/1000) ≤
      totalMass C true + (n:ℝ)/20 + 40000 * (B + L + 1) := by
  obtain ⟨H, ⟨Z, hz, hz', P, e, hs⟩, hr⟩ := h
  have h0 := Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    avg_mono fun D => neutral_accept hs hr D t
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    avg_mono fun D => planted_accept hs D t
  simp only [avg_sub, avg_const, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
  have ht := transfer P e hs.nonneg hs.total hs.factor
  have he := spec_energy hs
  obtain ⟨G, hg, hG, _⟩ := hs.stable (fun _ => false) (fun _ => false)
  have hb : 0 ≤ B := (Finset.sum_nonneg fun t _ => hg (fun _ => false) t).trans (hG _)
  unfold energy at he
  unfold totalMass
  linarith only [h0, h1, ht, he, hs.size, hb]

end Tape

variable {Ω : Type} [Fintype Ω]

theorem mass_exchange (P : Protocol n c k Ω) (a : Bool) :
    (∑ r, P.weight r * totalMass (P.cover r) a) =
    ∑ t : Fin n, avg (fun D => avg (fun X => avg (fun Y =>
        ∑ r, P.weight r * hit (P.cover r) (site D X t a) (site (rev D) Y t a)))) := by
  simp only [totalMass, mass, Finset.mul_sum, avg_sum, avg_mul]
  rw [Finset.sum_comm]

theorem totalMass_yes (P : Protocol n c k Ω) :
    (n : ℝ) * (2/3) ≤ ∑ r, P.weight r * totalMass (P.cover r) false := by
  rw [mass_exchange]
  have h : (n : ℝ) * (2/3) = ∑ _ : Fin n, avg (fun _ : W n =>
      avg (fun _ : W n => avg (fun _ : W n => (2:ℝ)/3))) := by simp [avg_const]
  rw [h]
  exact Finset.sum_le_sum (fun t _ => avg_mono fun D => avg_mono fun X => avg_mono fun Y =>
    P.yes _ _ (site_disjoint D X Y t))

theorem totalMass_no (P : Protocol n c k Ω) :
    (∑ r, P.weight r * totalMass (P.cover r) true) ≤ (n : ℝ) * (1/3) := by
  rw [mass_exchange]
  have h : (n : ℝ) * (1/3) = ∑ _ : Fin n, avg (fun _ : W n =>
      avg (fun _ : W n => avg (fun _ : W n => (1:ℝ)/3))) := by simp [avg_const]
  rw [h]
  exact Finset.sum_le_sum (fun t _ => avg_mono fun D => avg_mono fun X => avg_mono fun Y =>
    P.no _ _ (site_one D X Y t))

/-- Averaging the fixed-tape estimate gives a linear lower bound on
the sum of the stability and transcript-size budgets. -/
theorem transfer_bound (P : Protocol n c k Ω) {B L : ℝ}
    (f : ∀ C : Family n c k, Usable C B L) :
    (n:ℝ) ≤ 10^6 * (B + L + 1) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun r _ =>
    mul_le_mul_of_nonneg_left (family_bound (f (P.cover r))) (P.nonneg r)
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, P.total, one_mul] at h
  linarith only [totalMass_yes P, totalMass_no P, h, Nat.cast_nonneg (α := ℝ) n]

end UAM.Bounded
