import Lifting.Sparse.Basic
import Lifting.Sparse.ShiftFourier

/-!
# Exact sparsification of a sum of squares

Sampling signed Walsh characters with replacement preserves every
nonconstant Fourier coefficient of a square. The constant increase is
exactly its squared Walsh norm divided by the sample count minus one.
-/

noncomputable section
namespace Arbitrary.Sparse
open Finset
open scoped BigOperators
open Balanced (Word chi fourier)
open Balanced.Swap (Masks DegreeLT inversion sum_closed)
open Balanced.Positive (orth cutFourier)

variable {n d m : ℕ} {B δ : ℝ} {q f : Word n → ℝ}

/-- Each root separately admits a support of at most `m` Walsh characters. -/
def RootSupport (m : ℕ) (p : Word n → ℝ) : Prop :=
  ∃ U : Finset (Masks n), U.card ≤ m ∧ ∀ s, s ∉ U → fourier p s = 0

/-- Finite nonnegative combinations of squares of roots of strict degree
below `d` and Fourier sparsity at most `m`. -/
inductive SparseSOS (d m : ℕ) : (Word n → ℝ) → Prop
  | zero : SparseSOS d m (fun _ => 0)
  | square {p : Word n → ℝ} (hp : DegreeLT d p) (hs : RootSupport m p) :
      SparseSOS d m (fun z => p z ^ 2)
  | add {p q : Word n → ℝ} (hp : SparseSOS d m p) (hq : SparseSOS d m q) :
      SparseSOS d m (fun z => p z + q z)
  | scale {p : Word n → ℝ} {a : ℝ} (ha : 0 ≤ a) (hp : SparseSOS d m p) :
      SparseSOS d m (fun z => a * p z)

lemma SparseSOS.sum {J : Type} {p : J → Word n → ℝ} (s : Finset J)
    (hp : ∀ j, SparseSOS d m (p j)) : SparseSOS d m (fun z => ∑ j ∈ s, p j z) :=
  sum_closed _ .zero (fun _ _ => SparseSOS.add) s p hp

lemma SparseSOS.forget (h : SparseSOS d m q) : Balanced.Swap.SOS d q := by
  induction h with
  | zero => exact .zero
  | square hp _ => exact .square hp
  | add _ _ ia ib => exact .add ia ib
  | scale ha _ ia => exact .scale ha ia

lemma RootSupport.zero : RootSupport (n := n) 0 (fun _ => 0) :=
  ⟨∅, by simp, by simp [fourier]⟩

lemma RootSupport.walsh (s : Masks n) : RootSupport 1 (chi s) := by
  refine ⟨{s}, by simp, ?_⟩
  intro t ht
  have h : s ≠ t := fun e => ht (by simp [e])
  rw [orth, ite_eq_right h]

lemma RootSupport.addWalsh {p : Word n → ℝ} (hp : RootSupport m p)
    (a : ℝ) (s : Masks n) : RootSupport (m+1) (fun z => p z + a * chi s z) := by
  obtain ⟨U,hc,hu⟩ := hp
  refine ⟨insert s U, (card_insert_le _ _).trans (by omega), ?_⟩
  intro t ht
  have h : s ≠ t := fun e => ht (by simp [e])
  rw [fourier_plus_walsh, hu t (fun h' => ht (mem_insert_of_mem h')), ite_eq_right h]
  ring

lemma RootSupport.mono {p : Word n → ℝ} {k : ℕ} (h : RootSupport m p)
    (hk : m ≤ k) : RootSupport k p := by
  obtain ⟨U,hc,hu⟩ := h
  exact ⟨U,hc.trans hk,hu⟩

lemma SparseSOS.const (hd : 1 ≤ d) (hm : 1 ≤ m) (h : 0 ≤ B) :
    SparseSOS (n := n) d m (fun _ => B) := by
  have hs : (∅ : Masks n).card < d := by rw [card_empty]; omega
  have hx := SparseSOS.scale h (SparseSOS.square
    (walsh_degree hs) ((RootSupport.walsh ∅).mono hm))
  simpa only [walsh_sq, mul_one] using hx

/-- Unnormalized second moment after `k` draws, with a fixed offset `u`.
Each step inserts one frequency into the current offset. -/
lemma sparse_moment {p : Word n → ℝ} (hp : DegreeLT d p)
    {L : ℝ} (hL : L = ∑ s, |fourier p s|) (hl : 0 < L)
    (k : ℕ) {j : ℕ} {u : Word n → ℝ} (hu : DegreeLT d u)
    (hs : RootSupport j u) (hj : j + k ≤ m) :
    SparseSOS d m (fun z => (u z + k * p z)^2 + k * (L^2 - p z ^ 2)) := by
  induction k generalizing j u with
  | zero =>
    simpa only [Nat.cast_zero, zero_mul, add_zero] using
      (SparseSOS.square hu (hs.mono (show j ≤ m by omega)))
  | succ k ih =>
    simp only [Nat.cast_succ]
    simp_rw [← walsh_moment hL hl]
    apply SparseSOS.sum
    intro s
    by_cases h : fourier p s = 0
    · simp only [h, abs_zero, zero_div, zero_mul]
      exact .zero
    have hd : s.card < d := lt_of_not_ge fun h' => h (high_zero hp _ h')
    exact .scale (div_nonneg (abs_nonneg _) hl.le)
      (ih (.add hu (.smul _ (walsh_degree hd)))
        (hs.addWalsh (L * drawSign (fourier p s)) s) (by omega))

lemma sparse_square (hm : 2 ≤ m) {p : Word n → ℝ} (hp : DegreeLT d p) :
    SparseSOS d m (fun z => p z ^ 2 + (∑ s, |fourier p s|)^2 / ((m:ℝ)-1)) := by
  set L := ∑ s, |fourier p s| with hL
  have hn : 0 ≤ L := hL.symm ▸ sum_nonneg fun _ _ => abs_nonneg _
  rcases hn.eq_or_lt with h|h
  · have hz (z : Word n) : p z = 0 :=
      abs_nonpos_iff.mp ((abs_le_fourier p z).trans (by rw [← hL, h]))
    simp only [hz, ← h, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, add_zero]
    exact .zero
  have h₁ : 0 < (m:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have h₂ : 0 < (m:ℝ) := by linarith
  have hr := sparse_moment hp hL h m .zero RootSupport.zero (show 0+m ≤ m by omega)
  have step (z : Word n) :
      p z ^ 2 + L^2 / ((m:ℝ)-1) =
      ((m:ℝ)*((m:ℝ)-1))⁻¹ * ((0 + m * p z)^2 + m * (L^2 - p z ^ 2)) := by
    field_simp
    ring
  simp_rw [step]
  exact .scale (by positivity) hr


/-- Exact shift of the full budget. An unused part of the bound is filled
by a constant square. -/
theorem sparsify (hd : 1 ≤ d) (hm : 2 ≤ m) (hq : Budget d q B) :
    SparseSOS d m (fun z => q z + B / ((m:ℝ)-1)) := by
  obtain ⟨J,hJ,a,p,ha,hp,he,hB⟩ := hq
  have h₁ : 0 < (m:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  have ht := SparseSOS.sum (univ : Finset J)
    (fun j => SparseSOS.scale (ha j) (sparse_square hm (hp j)))
  have hc := SparseSOS.const (n := n) hd (show 1 ≤ m by omega)
    (div_nonneg (sub_nonneg.mpr hB) h₁.le)
  convert ht.add hc using 1
  funext z
  simp only [he, mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div]
  ring

lemma Budget.degree (h : Budget (d+1) q B) : DegreeLT (2*d+1) q := by
  obtain ⟨J,hJ,a,p,ha,hp,he,hB⟩ := h
  rw [funext he]
  refine sum_closed _ .zero (fun _ _ => DegreeLT.add) univ
    (fun j z => a j * (p j z)^2) ?_
  intro j
  simp only [sq]
  exact .smul _ (root_mul_degree (hp j) (hp j))

/-- Add a Fourier-norm correction with roots on at most two characters. -/
lemma sparse_cut_error (hm : 2 ≤ m)
    (he : (∑ s, |fourier f s|) ≤ δ) :
    SparseSOS (d+1) m (fun z => cutFourier (2*d) f z + δ) := by
  have hc := SparseSOS.const (n := n) (show 1 ≤ d+1 by omega) (show 1 ≤ m by omega)
    (sub_nonneg.mpr he)
  have term (s : Masks n) :
      SparseSOS (d+1) m (fun z =>
        (if s.card ≤ 2*d then fourier f s * chi s z else 0) + |fourier f s|) := by
    by_cases hs : s.card ≤ 2*d
    · simp only [hs, ↓reduceIte]
      obtain ⟨a,b,ha,hb,hab⟩ := walsh_split hs
      simp_rw [walsh_split_sq (fourier f s) hab]
      exact .scale (by positivity) (.square
        (.add (walsh_degree ha) (.smul _ (walsh_degree hb)))
        (((RootSupport.walsh a).addWalsh _ b).mono hm))
    · simp only [hs, ↓reduceIte, zero_add]
      exact SparseSOS.const (by omega) (by omega) (abs_nonneg _)
  have ht := (SparseSOS.sum univ term).add hc
  simp only [sum_add_distrib, add_assoc, add_sub_cancel] at ht
  exact ht

/-- A Fourier-ℓ₁ approximant with a root budget yields an exact sparse SOS
certificate for the shifted Walsh truncation. -/
theorem shifted_cut (hm : 2 ≤ m) (hq : Budget (d+1) q B)
    (he : (∑ s, |fourier (fun z => f z - q z) s|) ≤ δ) :
    SparseSOS (d+1) m
      (fun z => cutFourier (2*d) f z + (δ + B / ((m:ℝ)-1))) := by
  have h := (sparsify (by omega) hm hq).add (sparse_cut_error (d := d) hm he)
  convert h using 1
  funext z
  rw [← cut_sub_root f hq.degree]
  ring


lemma Budget.nonneg (h : Budget d q B) : 0 ≤ B := by
  obtain ⟨J,hJ,a,p,ha,_,_,hB⟩ := h
  exact le_trans (sum_nonneg fun j _ => mul_nonneg (ha j) (sq_nonneg _)) hB

lemma walsh_shift_error (f q : Word n → ℝ) (h : 0 ≤ B) :
    (∑ s, |fourier (fun z => f z - (q z + B)) s|) ≤
    (∑ s, |fourier (fun z => f z - q z) s|) + B := by
  have hs (s : Masks n) : fourier (fun z => f z - (q z + B)) s =
      fourier (fun z => f z - q z) s - (if s = ∅ then B else 0) := by
    have hh : fourier (fun z => f z - (q z + B)) s =
        fourier (fun z => f z - q z) s - B * fourier (chi ∅) s := by
      simp only [fourier, chi, prod_empty, sub_mul, one_mul, sub_add_eq_sub_sub,
        expect_sub_distrib, ← mul_expect]
    rw [hh, orth]
    by_cases h₀ : s = ∅
    · simp [h₀]
    · simp [h₀, Ne.symm h₀]
  simp_rw [hs]
  have ht := sum_le_sum (s := (univ : Finset (Masks n)))
    (fun s _ => abs_sub (fourier (fun z => f z - q z) s) (if s = ∅ then B else 0))
  simpa only [sum_add_distrib, apply_ite abs, abs_of_nonneg h, abs_zero,
    sum_ite_eq', mem_univ, ↓reduceIte] using ht

/-- Preserve the original cutoff with an explicit Fourier-ℓ₁ loss. -/
theorem sparsify_error (hd : 1 ≤ d) (hm : 2 ≤ m) (hq : Budget d q B)
    (he : (∑ s, |fourier (fun z => f z - q z) s|) ≤ δ) :
    ∃ p, SparseSOS d m p ∧
      (∑ s, |fourier (fun z => f z - p z) s|) ≤ δ + B / ((m:ℝ)-1) := by
  have h₁ : 0 < (m:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  exact ⟨_, sparsify hd hm hq,
    (walsh_shift_error f q (div_nonneg hq.nonneg h₁.le)).trans (by gcongr)⟩

end Arbitrary.Sparse
