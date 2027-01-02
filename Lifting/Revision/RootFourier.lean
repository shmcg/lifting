import Lifting.Revision.RootDefs
import Lifting.Sparse.Hyper

/-!
Fourier degree and absolute Fourier mass of the single-square root.
We track both bounds through the polynomial recursion, using convolution
on the Walsh cube for multiplication.
-/
noncomputable section
namespace CliquePSD
open Finset Balanced
open scoped BigOperators symmDiff

variable {n d e : ℕ} {a b : ℝ} {f g : Word n → ℝ}

private def FB (d : ℕ) (a : ℝ) (f : Word n → ℝ) : Prop :=
  (∀ s : Finset (Fin n), d < s.card → fourier f s = 0) ∧
    (∑ s, |fourier f s|) ≤ a

private theorem FB.weaken (hf : FB d a f) (h : d ≤ e) (l : a ≤ b) : FB e b f :=
  ⟨fun s hs => hf.1 s (h.trans_lt hs), hf.2.trans l⟩

private theorem FB.add (hf : FB d a f) (hg : FB e b g) :
    FB (max d e) (a + b) (fun z => f z + g z) := by
  have he (s : Finset (Fin n)) :
      fourier (fun z => f z + g z) s = fourier f s + fourier g s := by
    simp only [fourier, add_mul, expect_add_distrib]
  constructor
  · intro s hs
    rw [he, hf.1 s (by omega), hg.1 s (by omega), zero_add]
  · simp_rw [he]
    refine le_trans (sum_le_sum fun s _ => abs_add_le (fourier f s) (fourier g s)) ?_
    rw [sum_add_distrib]
    exact add_le_add hf.2 hg.2

private theorem FB.scale (hf : FB d a f) (r : ℝ) :
    FB d (|r| * a) (fun z => r * f z) := by
  have he (s : Finset (Fin n)) :
      fourier (fun z => r * f z) s = r * fourier f s := by
    simp only [fourier, mul_assoc, ← mul_expect]
  constructor
  · intro s hs
    rw [he, hf.1 s hs, mul_zero]
  · simp only [he, abs_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hf.2 (abs_nonneg _)

private theorem FB.sub (hf : FB d a f) (hg : FB e b g) :
    FB (max d e) (a + b) (fun z => f z - g z) := by
  simpa only [abs_neg, abs_one, one_mul, neg_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

private theorem FB.mul (hf : FB d a f) (hg : FB e b g) :
    FB (d + e) (a * b) (fun z => f z * g z) := by
  constructor
  · intro s hs
    rw [Arbitrary.Sparse.fourier_mul]
    apply sum_eq_zero
    intro t _
    by_cases ht : e < t.card
    · rw [hg.1 t ht, mul_zero]
    have : s.card ≤ (s ∆ t).card + t.card := calc
      _ ≤ ((s ∆ t) ∪ t).card := card_le_card (by
        intro i hi
        by_cases he : i ∈ t <;> simp [he, hi])
      _ ≤ _ := card_union_le _ _
    rw [hf.1 _ (by omega), zero_mul]
  · have hperm (t : Finset (Fin n)) :
        ∑ s, |fourier f (s ∆ t)| = ∑ s, |fourier f s| := by
      let p : Equiv.Perm (Finset (Fin n)) :=
        Function.Involutive.toPerm (fun s => s ∆ t) (by
          intro s
          ext i
          simp only [mem_symmDiff]
          tauto)
      exact Fintype.sum_equiv p _ _ fun _ => rfl
    simp_rw [Arbitrary.Sparse.fourier_mul f g]
    refine le_trans (sum_le_sum fun s _ => abs_sum_le_sum_abs _ _) ?_
    rw [sum_comm]
    simp only [abs_mul, ← sum_mul, hperm, ← mul_sum]
    exact mul_le_mul hf.2 hg.2 (sum_nonneg fun _ _ => abs_nonneg _)
      ((sum_nonneg fun _ _ => abs_nonneg _).trans hf.2)

private theorem FB.one : FB (n := n) 0 1 (fun _ => 1) := by
  have he : (fun _ : Word n => (1:ℝ)) = chi (∅ : Finset (Fin n)) := by
    ext z
    simp [chi]
  rw [he]
  constructor
  · intro s hs
    rw [Positive.orth, ite_eq_right (by rintro rfl; simp at hs)]
  · simp [Positive.orth, apply_ite (abs (α:=ℝ))]

private theorem FB.signs : FB 1 (n:ℝ) (OddMid.signs (n:=n)) := by
  have he (s : Finset (Fin n)) :
      fourier OddMid.signs s = ∑ i, fourier (chi {i}) s := by
    simp [fourier,chi,OddMid.signs,sum_mul,expect_sum_comm]
  constructor
  · intro s hs
    rw [he]
    apply sum_eq_zero
    intro i _
    rw [Positive.orth, ite_eq_right (by rintro rfl; simp at hs)]
  · simp_rw [he]
    refine le_trans (sum_le_sum fun s _ => abs_sum_le_sum_abs _ _) ?_
    rw [sum_comm]
    simp [Positive.orth, apply_ite (abs (α:=ℝ))]

private def deg (k : ℕ) := 2 * 2^k - 2
private def budget (k : ℕ) := (16:ℝ)^(2^k - 1 : ℕ)

private theorem recursion {x : Word n → ℝ} (hx : FB 1 1 x) (k : ℕ) :
    FB (deg k) (budget k) (fun z => G k (x z)) ∧
    FB (deg k) (budget k) (fun z => F k (x z)) ∧
    FB (deg k) (budget k) (fun z => D k (x z)) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simpa [deg, budget, G] using (FB.one (n := n))
    · simpa [deg, budget, F] using (FB.one (n := n))
    · simp [FB, deg, budget, D, fourier]
  | succ k ih =>
    obtain ⟨hg,hf,hd⟩ := ih
    have hk : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
    have hb : 1 ≤ budget k := one_le_pow₀ (by norm_num)
    have he : budget (k+1) = 16 * budget k * budget k := by
      unfold budget
      rw [mul_assoc, ← pow_add, ← pow_succ']
      congr 1
      rw [pow_succ]
      omega
    have hp := FB.one.sub ((hx.mul hx).mul hg)
    have hdeg : deg (k+1) = 2 + 2 * deg k := by
      unfold deg
      rw [pow_succ]
      omega
    rw [he, hdeg]
    simp only [G, F, D, sq]
    refine ⟨((hg.scale 4).mul hp).weaken (by omega) ?_, (hf.mul hp).weaken (by omega) ?_,
        (hd.add ((hx.mul hf).mul hg)).weaken (by omega) ?_⟩
    · norm_num
      nlinarith [sq_nonneg (budget k - 1)]
    · nlinarith [sq_nonneg (budget k - 1)]
    · nlinarith [sq_nonneg (budget k - 1)]

/-- Degree and Fourier ℓ₁ bounds for the single-square witness. -/
theorem root_budget (hn : 3 ≤ n) (k : ℕ) :
    (∀ s : Finset (Fin n), 4*2^k < s.card → fourier (root (n:=n) k) s = 0) ∧
      (∑ s, |fourier (root (n:=n) k) s|) ≤ n + (16:ℝ)^(2^k : ℕ) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hx : FB 1 1 (fun z : Word n => OddMid.signs z / n) := by
    have h := FB.signs (n:=n) |>.scale ((n:ℝ)⁻¹)
    rw [abs_of_pos (inv_pos.mpr hn0), inv_mul_cancel₀ hn0.ne'] at h
    simpa only [div_eq_inv_mul] using h
  have hd := (recursion hx k).2.2
  have h := FB.signs.sub (hd.scale ((4*(n:ℝ))⁻¹))
  unfold root
  simp only [div_eq_inv_mul] at h ⊢
  apply h.weaken
  · unfold deg
    have hk : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
    omega
  · refine add_le_add le_rfl ?_
    have he : |((4*(n:ℝ))⁻¹)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith)
    refine (mul_le_of_le_one_left (by unfold budget; positivity) he).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

end CliquePSD
