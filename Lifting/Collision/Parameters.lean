module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The cubic parameter bound

Choose the grid width proportional to the number of bits per rectangle index
divided by the number of bits per word. This simultaneously controls bad rows,
the density of surviving edges and the full protocol size.
-/

@[expose] public section

namespace Collision

private def gridFactor (k : ℕ) : ℕ :=
  2 * (k + 2*(k+4)) * (1+k+k^2) * ((8*k)^k)^2

private lemma grid_density {k t r : ℕ} (hk : 0 < k) (ht : 0 < t)
    (he : 2*r * (1+k+k^2) * ((8*k)^k)^2 = t^2) :
    ((2*r : ℕ) : ℝ) * (1 / (t : ℝ)^2 + k * (1 / (t : ℝ)) / t + (k : ℝ)^2 / (t : ℝ)^2)
        ≤ (((8 * k : ℝ)⁻¹)^k)^2 := by
  rw [inv_pow, inv_pow, ← one_div]
  calc
    _ = ((2*r : ℕ) : ℝ) * (1+k+(k:ℝ)^2) / (t:ℝ)^2 := by
      field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast he.le

private lemma grid_choice {k a ℓ : ℕ} (hk : 0 < k) (hl : 0 < ℓ) (hla : ℓ ≤ a) :
    ∃ t r : ℕ, 0 < t ∧ a*(k*t)+2*((k+4)*a) ≤ ℓ*r ∧
      ((2*r : ℕ) : ℝ) * (1 / (t : ℝ)^2 + k * (1 / (t : ℝ)) / t + (k : ℝ)^2 / (t : ℝ)^2)
        ≤ (((8 * k : ℝ)⁻¹)^k)^2 ∧
      ℓ * t ≤ (2 * gridFactor k) * a := by
  let x := a/ℓ+1
  let M := gridFactor k
  have hx : 0 < x := Nat.succ_pos _
  have hM : 0 < M := by unfold M gridFactor; positivity
  have hax : a ≤ ℓ * x := (Nat.lt_mul_div_succ a hl).le
  have hxa : ℓ * x ≤ 2 * a := by
    unfold x
    rw [mul_add, mul_one]
    have := Nat.mul_div_le a ℓ
    omega
  refine ⟨M*x, (k + 2*(k+4))*M*x^2, by positivity, ?_, ?_, ?_⟩
  · calc
      _ ≤ (ℓ*x)*(k*(M*x)) + 2*((k+4)*(ℓ*x)) := by gcongr
      _ ≤ (ℓ*x)*(k*(M*x)) + 2*((k+4)*(ℓ*x))*(M*x) := by
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ = _ := by ring
  · apply grid_density hk (by positivity)
    have h : 2 * (k + 2*(k+4)) * (1+k+k^2) * ((8*k)^k)^2 = M := rfl
    calc
      _ = (2 * (k + 2*(k+4)) * (1+k+k^2) * ((8*k)^k)^2) * M * x^2 := by ring
      _ = _ := by rw [h]; ring
  · calc
      _ = M * (ℓ * x) := by ring
      _ ≤ M * (2*a) := by gcongr
      _ = _ := by change _ = 2 * M * a; ring

private def budget (k c v : ℕ) : ℕ :=
  let B := 1 + (k+18)*(k*(k+1)*v)
  let G := (k+18)*((k+1)*v^2)
  let H := G + c*(B+1)^2
  let D := B + 2*(k+18)
  (H+1)*(4*k+1) + (D+1) + (k+3) + 3

private lemma cubic_cost {k c a ℓ t v : ℕ} (hl : 0 < ℓ) (hla : ℓ ≤ a) (ht : ℓ * t ≤ v * a) :
    let w := (k+18)*ℓ
    let b := a + w * (k*(k+1)*t)
    let g := w * ((k+1)*t^2)
    let h := g + c*(b+1)^2
    let d := b + 2*w
    (h+1)*(2*k*(a+1)+1) + (d+1) + (a+k+2) + (a+2) ≤ budget k c v * a^3 := by
  intro w b g h d
  let B := 1 + (k+18)*(k*(k+1)*v)
  let G := (k+18)*((k+1)*v^2)
  let H := G + c*(B+1)^2
  let D := B + 2*(k+18)
  have ha : 1 ≤ a := hl.trans_le hla
  have ht' : t ≤ v * a := (Nat.le_mul_of_pos_left t hl).trans ht
  have hb : b ≤ B * a := by
    calc
      b = a + (k+18)*(k*(k+1)*(ℓ*t)) := by unfold b w; ring
      _ ≤ a + (k+18)*(k*(k+1)*(v*a)) := by gcongr
      _ = B * a := by unfold B; ring
  have hg : g ≤ G * a^2 := by
    calc
      g = (k+18)*((k+1)*((ℓ*t)*t)) := by unfold g w; ring
      _ ≤ (k+18)*((k+1)*((v*a)*(v*a))) := by gcongr
      _ = G * a^2 := by unfold G; ring
  have hb' : b+1 ≤ (B+1)*a := by rw [add_mul, one_mul]; exact Nat.add_le_add hb ha
  have hh : h+1 ≤ (H+1)*a^2 := by
    calc
      _ ≤ G*a^2 + c*((B+1)*a)^2 + a^2 := by
        unfold h
        exact Nat.add_le_add (Nat.add_le_add hg (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb' _)))
          (Nat.one_le_pow 2 a ha)
      _ = _ := by unfold H; ring
  have hd : d+1 ≤ (D+1)*a := by
    calc
      _ ≤ B*a + 2*((k+18)*a) + a := by unfold d w; gcongr
      _ = _ := by unfold D; ring
  have hr : 2*k*(a+1)+1 ≤ (4*k+1)*a := by
    calc
      _ ≤ 2*k*(a+a)+a := by gcongr
      _ = _ := by ring
  have h₁ : a+k+2 ≤ (k+3)*a := by nlinarith
  have h₂ : a+2 ≤ 3*a := by omega
  have ha3 : a ≤ a^3 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ (H+1)*a^2*((4*k+1)*a) + (D+1)*a^3 + (k+3)*a^3 + 3*a^3 := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hh hr)
        (hd.trans (Nat.mul_le_mul_left _ ha3))) (h₁.trans (Nat.mul_le_mul_left _ ha3)))
        (h₂.trans (Nat.mul_le_mul_left _ ha3))
    _ = _ := by change _ = ((H+1)*(4*k+1) + (D+1) + (k+3) + 3)*a^3; ring

/-- Simultaneous choices of all internal parameters with a fixed cubic budget. -/
theorem parameters (k c : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℕ, ∀ {ℓ a : ℕ}, 0 < ℓ → ℓ ≤ a → C*a^3 ≤ 2^ℓ →
    ∃ t r : ℕ, 0 < t ∧ a*(k*t)+2*((k+4)*a) ≤ ℓ*r ∧
      ((2*r : ℕ) : ℝ) * (1 / (t : ℝ)^2 + k * (1 / (t : ℝ)) / t + (k : ℝ)^2 / (t : ℝ)^2)
        ≤ (((8 * k : ℝ)⁻¹)^k)^2 ∧
      let w := (k+18)*ℓ
      let b := a + w * (k*(k+1)*t)
      let g := w * ((k+1)*t^2)
      let h := g + c*(b+1)^2
      let d := b + 2*w
      (h+1)*(2*k*(a+1)+1) + (d+1) + (a+k+2) + (a+2) ≤ 2^ℓ := by
  refine ⟨budget k c (2 * gridFactor k), ?_⟩
  intro ℓ a hl hla hC
  obtain ⟨t,r,ht,hr,hp,hg⟩ := grid_choice (k := k) (by omega) hl hla
  refine ⟨t,r,ht,hr,hp,?_⟩
  exact (cubic_cost (k := k) (c := c) hl hla hg).trans hC

end Collision
