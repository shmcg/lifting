/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.SmoothDefs
public import Lifting.AM.Bounded.Weights

/-!
# Progress and accuracy averaged over auxiliary splits

The averaged logarithmic potential controls the number of proposals.
When both players choose the dummy, small scores and the bound on the
accumulated losses give an intermediate orientation at the old noise rate.
-/

@[expose] public noncomputable section
namespace UAM.Bounded

variable {n b : ℕ} {I : Type} [Fintype I] {τ : ℝ}

theorem phi_lb (ht : 0 < τ) (hu : τ ≤ 1/100) (b : ℕ) (D : W n)
    (A B : W n → I → ℝ) : -201 * (b:ℝ) ≤ phi b τ D A B := by
  simpa only [phi, smooth_const] using
    smooth_mono ht.le (by linarith : τ ≤ 1) D (f := fun _ => -201*(b:ℝ))
      (fun E => cost_lb b (A E) (B E))

theorem phi_zero (ht : 0 < τ) (hu : τ ≤ 1/100) (hb : 1 ≤ b)
    (hc : Fintype.card I ≤ 2^b) (D : W n) :
    phi b τ D (fun _ (_ : I) => 0) (fun _ _ => 0) ≤ (b:ℝ)+1 := by
  simpa only [phi, smooth_const] using
    smooth_mono ht.le (by linarith : τ ≤ 1) D
      (f := fun _ => cost b (fun _ : I => 0) (fun _ => 0)) (g := fun _ => (b:ℝ)+1)
      (fun _ => cost_zero hb hc)

theorem phi_drop (ht : 0 < τ) (hu : τ ≤ 1/100) (_hb : 1 ≤ b) (D : W n)
    (A B p q : W n → I → ℝ) (hp : ∀ E i, 0 ≤ p E i ∧ p E i ≤ 1)
    (hq : ∀ E i, 0 ≤ q E i ∧ q E i ≤ 1)
    (h : 0.149 ≤ smooth τ D (point b A B p) + smooth τ D (point b A B q)) :
    phi b τ D (upd A p) (upd B q) + 0.0065 ≤ phi b τ D A B := by
  have hc := smooth_mono ht.le (by linarith : τ ≤ 1) D
    (f := fun E => cost b (upd A p E) (upd B q E) +
      0.044 * (point b A B p E + point b A B q E))
    (g := fun E => cost b (A E) (B E))
    (fun E => cost_drop b (A E) (B E) (p E) (q E) (hp E) (hq E))
  rw [smooth_add, smooth_mul, smooth_add] at hc
  unfold phi
  linarith only [hc, h]

theorem mid_bound (hb : 1 ≤ b) (A B p : W n → I → ℝ) (j : I)
    (ha : ∀ E, 0 ≤ A E j) (hb' : ∀ E, 0 ≤ B E j)
    (hp : ∀ E i, 0 ≤ p E i ∧ p E i ≤ 1) (E : W n) :
    0 ≤ mid b A B p j E ∧ mid b A B p j E ≤ 1 :=
  (orient_bounds hb (A E) (B E) (p E) j (ha E) (hb' E) (hp E)).1

private lemma small_charge (hb : 1 ≤ b) (D : W n) (f : W n → ℝ)
    (hl : smooth τ D f ≤ 16*(b:ℝ)) :
    smooth τ D (fun E => f E / (200*(b:ℝ))) ≤ 0.08 := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  simp only [div_eq_mul_inv, smooth_mul_right]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < 200*(b:ℝ))]
  linarith only [hl]

theorem mid_high (ht : 0 < τ) (hu : τ ≤ 1/100) (hb : 1 ≤ b) (D : W n)
    (A B p : W n → I → ℝ) (j : I)
    (ha : ∀ E, 0 ≤ A E j) (hb' : ∀ E, 0 ≤ B E j)
    (hp : ∀ E i, 0 ≤ p E i ∧ p E i ≤ 1)
    (hs : smooth τ D (point b A B (fun E i => 1 - p E i)) ≤ 0.151)
    (hl : smooth τ D (fun E => A E j) ≤ 16*(b:ℝ)) :
    0.76 ≤ smooth τ D (mid b A B p j) := by
  have h := smooth_mono ht.le (by linarith : τ ≤ 1) D
    (f := fun E => 1 - mid b A B p j E)
    (g := fun E => point b A B (fun E i => 1 - p E i) E + A E j / (200*(b:ℝ)) + 0.001)
    (fun E => (orient_bounds hb (A E) (B E) (p E) j (ha E) (hb' E) (hp E)).2.2)
  rw [smooth_sub, smooth_const, smooth_add, smooth_add, smooth_const] at h
  linarith only [h, hs, small_charge hb D _ hl]

theorem mid_low (ht : 0 < τ) (hu : τ ≤ 1/100) (hb : 1 ≤ b) (D : W n)
    (A B p : W n → I → ℝ) (j : I)
    (ha : ∀ E, 0 ≤ A E j) (hb' : ∀ E, 0 ≤ B E j)
    (hp : ∀ E i, 0 ≤ p E i ∧ p E i ≤ 1)
    (hs : smooth τ D (point b A B p) ≤ 0.151)
    (hl : smooth τ D (fun E => B E j) ≤ 16*(b:ℝ)) :
    smooth τ D (mid b A B p j) ≤ 0.24 := by
  have h := smooth_mono ht.le (by linarith : τ ≤ 1) D
    (f := mid b A B p j)
    (g := fun E => point b A B p E + B E j / (200*(b:ℝ)))
    (fun E => (orient_bounds hb (A E) (B E) (p E) j (ha E) (hb' E) (hp E)).2.1)
  rw [smooth_add] at h
  linarith only [h, hs, small_charge hb D _ hl]

end UAM.Bounded
