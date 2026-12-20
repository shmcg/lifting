import PCProof.Potential
import PCProof.Entropy

/-!
A uniform choice of the outer alphabet. For N ≤ b(r+1), take t=8b+1 colors,
L=32t² and m=L^(8b). Relative to W=L^N choose heavy-row cutoff 1/W³
and deficient-section cutoff 1/W. This leaves both exceptional sets with
density at most 2/16^N.
-/

namespace PCL

open Finset
open scoped Classical

theorem independent_vol {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}
    [NeZero m] (r : ℕ) (B : Set (I → Fin m → Bool)) :
    (m : ℝ) ^ (r+1) * (vol {p : (I → Fin m) × (I → Fin m → Bool) |
      Bad r B p.1 p.2}) ^ 2 ≤ (3:ℝ)^Fintype.card I := by
  let A := (I → Fin m) × (I → Fin m → Bool)
  let S := {p : A | Bad r B p.1 p.2}
  have H : S.ncard = (univ.filter (fun p : A => Bad r B p.1 p.2)).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext
    simp [S]
  have hn : 0 < (Fintype.card A : ℝ) := by
    have : Nonempty A := ⟨(fun _ => 0, fun _ _ => false)⟩
    exact_mod_cast (Fintype.card_pos (α := A))
  change _ * ((S.ncard : ℝ) / (Fintype.card A : ℝ)) ^ 2 ≤ _
  rw [H, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact_mod_cast independent_bound (I := I) m r (NeZero.pos m) B

private lemma selector_bound {b n r : ℕ} {L w v m : ℝ}
    (hn : n ≤ b * (r+1)) (hL : 32 ≤ L) (hw : w = L^n) (hm : m = L^(8*b))
    (h : m ^ (r+1) * v^2 ≤ 3^n) :
    v / (1/w^3) ≤ 1/16^n := by
  have hL' : 1 ≤ L := by linarith
  have hw' : 0 < w := by rw [hw]; positivity
  have hpow : w^8 ≤ m^(r+1) := by
    rw [hm, hw, ← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ hL' (by rw [mul_comm n, mul_assoc]; exact Nat.mul_le_mul_left 8 hn)
  have hv : v * w^4 ≤ 2^n := by
    have hv2 : (v * w^4)^2 ≤ ((2:ℝ)^n)^2 := calc
      _ = w^8 * v^2 := by ring
      _ ≤ m^(r+1) * v^2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ ≤ 3^n := h
      _ ≤ ((2:ℝ)^2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    exact le_of_sq_le_sq hv2 (by positivity)
  have hw32 : (2:ℝ)^n * 16^n ≤ w := by
    rw [← mul_pow, hw]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num; exact hL) _
  calc
    _ = (v*w^4)/w := by field_simp
    _ ≤ 2^n / w := div_le_div_of_nonneg_right hv hw'.le
    _ ≤ 1/16^n := by rw [div_le_div_iff₀ hw' (by positivity), one_mul]; exact hw32

private lemma table_bound {b n : ℕ} {L w m : ℝ} {t : ℕ}
    (hn : 0 < n) (hL : L = 32 * (t:ℝ)^2) (hw : w = L^n) (hm : m = L^(8*b))
    (ht : t = 8*b+1) :
    (t:ℝ) * ((t:ℝ)^n * (1/w)) + m^n * (2^n * (1/w^3) / (1/w))^t ≤ 2/16^n := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hL' : 32 ≤ L := by rw [hL]; nlinarith
  have hw' : 0 < w := by rw [hw]; positivity
  have hwsmall : (16:ℝ)^n ≤ w :=
    hw.symm ▸ pow_le_pow_left₀ (by norm_num) (show (16:ℝ) ≤ L by linarith) n
  have h1 : (t:ℝ) * ((t:ℝ)^n * (1/w)) ≤ 1/16^n := by
    have ht2 : (t:ℝ) ≤ (t:ℝ)^n := by simpa using pow_le_pow_right₀ ht' hn
    rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_div_iff₀ hw' (by positivity), one_mul]
    calc
      _ ≤ ((t:ℝ)^n * (t:ℝ)^n) * 16^n := by gcongr
      _ = ((t:ℝ) * t * 16)^n := by rw [mul_pow, mul_pow]
      _ ≤ w := by
        rw [hw, hL]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (t:ℝ)]) _
  have hd : 2^n * (1/w^3) / (1/w) ≤ 1/w := by
    have h2 : (2:ℝ)^n ≤ w := (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 16) n).trans hwsmall
    field_simp
    exact h2
  have h2 : m^n * (2^n * (1/w^3) / (1/w))^t ≤ 1/16^n := by
    have hmn : m^n = w^(8*b) := by rw [hw, hm, ← pow_mul, ← pow_mul, Nat.mul_comm]
    calc
      _ ≤ m^n * (1/w)^t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _)
        (by rw [hm]; positivity)
      _ = 1/w := by rw [hmn, ht, pow_succ, div_pow, one_pow]; field_simp
      _ ≤ 1/16^n := one_div_le_one_div_of_le (by positivity) hwsmall
  exact (add_le_add h1 h2).trans (by rw [← add_div]; norm_num)

private lemma size_bound {n s : ℕ} (hn : 0 < n) (hs : s ≤ 2^n) :
    (s:ℝ) * (2/16^n) * 2^n < 1 := by
  have hs' : (s:ℝ) ≤ 2^n := by exact_mod_cast hs
  have h2 : (2:ℝ) ≤ 2^n := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul]
  calc
    _ ≤ (2:ℝ)^n * 2^n * 2^n := by gcongr
    _ = ((2:ℝ) * 2 * 2)^n := by rw [mul_pow, mul_pow]
    _ < 16^n := pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'

theorem quant_cover (b : ℕ) (hb : 0 < b) :
    ∃ m : ℕ, 0 < m ∧ ∀ (J : Type) [Fintype J] [DecidableEq J] (r s : ℕ),
      0 < Fintype.card J → Fintype.card J ≤ b * (r + 1) → s ≤ 2^Fintype.card J →
      ∃ e : ℝ, (s:ℝ) * e * 2^Fintype.card J < 1 ∧
      ∀ B : Set (J → Fin m → Bool), ∃ (X : Set (J → Fin m)) (Y : Set (J → Fin m → Bool)),
      (∀ g y, Bad r B g y → g ∈ X ∨ y ∈ Y) ∧ vol X ≤ e ∧ vol Y ≤ e := by
  let t := 8*b+1
  let L := 32 * t^2
  let m := L^(8*b)
  have ht : 0 < t := Nat.succ_pos _
  have hL : 32 ≤ L := Nat.le_mul_of_pos_right _ (by positivity)
  have hm : 0 < m := by dsimp [m, L]; positivity
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero t := ⟨ht.ne'⟩
  refine ⟨m, hm, ?_⟩
  intro J _ _ r s hn hr hs
  let n := Fintype.card J
  let w : ℝ := (L:ℝ)^n
  have hw : 0 < w := by unfold w; positivity
  have hm' : (m:ℝ) = (L:ℝ)^(8*b) := by simp [m]
  have hL' : (L:ℝ) = 32 * (t:ℝ)^2 := by simp [L]
  refine ⟨2/16^n, size_bound hn hs, ?_⟩
  intro B
  have sat : ∀ g y z, Bad r B g y → z ∈ B → (∀ i, z i (g i) = y i (g i)) → Bad r B g z := by
    rintro g y z hy hz he
    refine ⟨hz, ?_⟩
    rintro ⟨S, hS, hc⟩
    exact hy.2 ⟨S,hS,fun x hx => hc x (fun i hi => (hx i hi).trans (he i).symm)⟩
  obtain ⟨X,Y,hcov,hX,hY⟩ := entropy_cover (t := t) B (Bad r B) (fun _ _ h => h.1) sat
    (d := 1/w^3) (η := 1/w) (by positivity) (by positivity)
  refine ⟨X,Y,hcov,hX.trans ?_,hY.trans ?_⟩
  · exact (selector_bound hr (L := (L:ℝ)) (by exact_mod_cast hL) rfl hm'
      (independent_vol r B)).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  · exact table_bound hn hL' rfl hm' rfl

end PCL

