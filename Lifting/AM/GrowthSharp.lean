/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.GrowthBase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sharp growth for small soundness

Use m for the inner product length, p(m) for its cost, and t for the
logarithm of the padded disjointness length. If the soundness exponent h(t)
dominates log t and is little-o of t², then every rational leading constant
below one holds infinitely often in the squared lower bound t² h(t).
-/

public section

namespace Cslib.Communication.Hierarchy.AM

open Filter

private theorem square_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : 4 * n ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul_right n hn
    rw [Nat.pow_succ 2 n]
    have he : (n + 1)^2 = n^2 + 2 * n + 1 := by ring
    omega

private theorem clog_small (k : ℕ) : ∀ᶠ q in atTop, k * Nat.clog 2 q ≤ q := by
  filter_upwards [eventually_gt_atTop (2^(k+4))] with q hq
  let n := Nat.clog 2 q
  have hn : k + 4 < n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hq
  calc
    k * n ≤ (n-2)*n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (n-1)^2 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n)
      rw [hm, Nat.add_sub_cancel_left, show 2 + m - 1 = m + 1 by omega]
      rw [show (m + 1)^2 = m * (2 + m) + 1 by ring]
      omega
    _ ≤ 2^(n-1) := square_le_two_pow _ (by omega)
    _ ≤ q := (Nat.pow_lt_of_lt_clog (by change n-1 < n; omega)).le

private theorem log_size (m q C : ℕ) (h : m ≤ C*q^2) (hC : C ≤ q) :
    40 * Nat.clog 2 m ≤ 120 * Nat.clog 2 q := by
  have hmq : m ≤ q^3 := by
    rw [pow_succ' q 2]
    exact h.trans (Nat.mul_le_mul_right _ hC)
  have hc : Nat.clog 2 m ≤ Nat.clog 2 q * 3 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_mul]
    exact hmq.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) q) _)
  omega

private theorem square_pad (B q u : ℕ) (hb : 1 ≤ B) (hs : 3 * B * u ≤ q) :
    B * (q+u)^2 ≤ (B+1)*q^2 := by
  have hu : u ≤ q := (Nat.le_mul_of_pos_left _ (by omega : 0 < 3*B)).trans hs
  calc
    B * (q+u)^2 = B * q^2 + B * (2*q*u + u*u) := by ring
    _ ≤ B * q^2 + B * (2*q*u + q*u) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hu) _)) _
    _ = B * q^2 + q * (3*B*u) := by ring
    _ ≤ B * q^2 + q * q := Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _
    _ = (B+1)*q^2 := by ring

private theorem lower_for_tail (B q r u v : ℕ) (hb : 1 ≤ B) (hr : 1 ≤ r)
    (hsmall : 4*(B+1)*(3*B+1)^2*r ≤ q^2)
    (hl : B*r*q^2 ≤ (B+1)*(u+1)^2) (hu : u ≤ r+v) :
    3 * B * (r+1) ≤ v := by
  by_contra! h
  have hlt : u+1 < (3*B+1)*(r+1) := by rw [add_mul, one_mul]; omega
  have hsq := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  have hle : (B+1)*((3*B+1)*(r+1))^2 ≤ B*r*q^2 := by
    calc
      _ ≤ (B+1)*((3*B+1)*(2*r))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)
      _ = r * (4*(B+1)*(3*B+1)^2*r) := by ring
      _ ≤ r * q^2 := Nat.mul_le_mul_left _ hsmall
      _ ≤ B*r*q^2 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hb)
  exact (Nat.mul_lt_mul_of_pos_left hsq (Nat.succ_pos B)).not_ge (hle.trans hl)

private theorem ratio_four (a b : ℕ) (hab : b < a) :
    b * (16*b+1+1)^4 ≤ a * (16*b+1)^4 := by
  apply le_trans _ (Nat.mul_le_mul_right _ hab)
  change b * (16*b+1+1)^4 ≤ (b+1) * (16*b+1)^4
  ring_nf
  gcongr <;> omega

private theorem sharp_bound (a b B q r u v h t : ℕ) (hb : 1 ≤ B)
    (hab : b*(B+1)^4 ≤ a*B^4) (hr : 1 ≤ r)
    (hsmall : 4*(B+1)*(3*B+1)^2*r ≤ q^2)
    (hl : B*r*q^2 ≤ (B+1)*(u+1)^2) (hu : u ≤ r+v)
    (ht : B*t^2 ≤ (B+1)*q^2) (hh : B*h ≤ (B+1)*r) :
    b*t^2*h ≤ a*v^2 := by
  have hv := lower_for_tail B q r u v hb hr hsmall hl hu
  have hp : B*(u+1)^2 ≤ (B+1)*v^2 := by
    apply le_trans _ (square_pad B v (r+1) hb hv)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 4) hb)
  calc
    B^4 * (b*t^2*h) = b*B^2 * (B*t^2 * (B*h)) := by ring
    _ ≤ b*B^2 * ((B+1)*q^2 * ((B+1)*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ht hh)
    _ = b*B*(B+1)^2 * (B*r*q^2) := by ring
    _ ≤ b*B*(B+1)^2 * ((B+1)*(u+1)^2) := Nat.mul_le_mul_left _ hl
    _ = b*(B+1)^3 * (B*(u+1)^2) := by ring
    _ ≤ b*(B+1)^3 * ((B+1)*v^2) := Nat.mul_le_mul_left _ hp
    _ = b*(B+1)^4 * v^2 := by ring
    _ ≤ a*B^4 * v^2 := Nat.mul_le_mul_right _ hab
    _ = B^4 * (a*v^2) := by ring

private theorem absorb_rounding {K q u w : ℕ} (hu : u ≤ q)
    (hw : 4*K*w ≤ (q+u)^2) : K*(w-u) ≤ q^2 := by
  have h : 4 * (K * w) ≤ 4 * q^2 := by
    calc
      _ = 4*K*w := by ring
      _ ≤ (q+u)^2 := hw
      _ ≤ (2*q)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 4*q^2 := by ring
  exact (Nat.mul_le_mul_left K (Nat.sub_le _ _)).trans (Nat.le_of_mul_le_mul_left h (by decide))

/-- If h(t) grows faster than log t but slower than t², the leading constant
one holds as a limsup for A(t) / (t√h(t)). We take squares and express this
with the integer parameters a,b, representing any rational b/a below one. -/
theorem growth_disj (p A h : ℕ → ℕ) (C : ℕ)
    (hlo : ∀ᶠ m in atTop, m ≤ C * (p m + 1)^2)
    (hhi : ∀ᶠ m in atTop, p m ≤ m+1)
    (hh : ∀ c : ℕ, ∀ᶠ t in atTop, c * Nat.clog 2 t ≤ h t ∧ c * h t ≤ t^2)
    (hstep : ∀ᶠ m in atTop, ∀ r t : ℕ, 1 ≤ r → r ≤ m^2 →
      40 * Nat.clog 2 m ≤ r → p m + 40 * Nat.clog 2 m ≤ t → r + 40 * Nat.clog 2 m ≤ h t →
      p (r*m) ≤ r + A t)
    (a b : ℕ) (_hb : 0 < b) (hab : b < a) :
    ∀ T, ∃ t≥T, b*t^2*h t ≤ a*(A t)^2 := by
  intro T
  let B := 16*b+1
  let K := 4*(B+1)*(3*B+1)^2
  let q (m : ℕ) := p m+1
  let u (m : ℕ) := 40 * Nat.clog 2 m
  let t (m : ℕ) := q m + u m
  let r (m : ℕ) := h (t m) - u m
  have hB : 1 ≤ B := by unfold B; omega
  have hK : 4 ≤ K := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)) |>.trans'
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
  have hq : Tendsto q atTop atTop := budget_tendsto hlo
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [hq.eventually (eventually_ge_atTop N)] with m hm
    exact hm.trans (Nat.le_add_right _ _)
  have hlog : ∀ᶠ m in atTop, u m ≤ 120 * Nat.clog 2 (q m) := by
    filter_upwards [hlo, hq.eventually (eventually_ge_atTop C)] with m hl hC
    exact log_size _ _ C hl hC
  have hnear : ∀ᶠ m in atTop, 3*B*u m ≤ q m := by
    filter_upwards [hlog, hq.eventually (clog_small (3*B*120))] with m hlg hcl
    apply (Nat.mul_le_mul_left (3*B) hlg).trans
    rw [← Nat.mul_assoc]
    exact hcl
  have hslack : ∀ᶠ m in atTop, (B+1)*u m ≤ h (t m) := by
    filter_upwards [hlog, ht.eventually (hh ((B+1)*120))] with m hlg hmass
    apply (Nat.mul_le_mul_left (B+1) hlg).trans
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (Nat.le_add_right _ _))).trans hmass.1
  have hr : ∀ᶠ m in atTop, 1 ≤ r m := by
    filter_upwards [hslack, eventually_ge_atTop 2] with m hsl hm
    have hu : 1 ≤ u m := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hm)
    have h2 : 2 * u m ≤ h (t m) := (Nat.mul_le_mul_right _ (show 2 ≤ B+1 by omega)).trans hsl
    unfold r
    omega
  obtain ⟨m, ⟨hrm, hsm, htlarge, hnear', hupp, hsmall, hbase, hm⟩, hg⟩ :=
    growth_step B hB hlo hr _ (hr.and (hslack.and ((ht.eventually (eventually_ge_atTop T)).and
      (hnear.and ((ht.eventually (hh (4*K))).and
        (hhi.and (hstep.and (eventually_ge_atTop 2))))))))
  have hrem : K * r m ≤ (q m)^2 :=
    absorb_rounding ((Nat.le_mul_of_pos_left _ (by omega : 0 < 3*B)).trans hnear') hupp.2
  have hcap : r m ≤ m^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    calc
      _ ≤ K * r m := Nat.mul_le_mul_right _ hK
      _ ≤ (q m)^2 := hrem
      _ ≤ (2*m)^2 := Nat.pow_le_pow_left (by unfold q; omega) _
      _ = 4*m^2 := by ring
  rw [Nat.add_mul, one_mul] at hsm
  have hgap : B * u m ≤ r m := Nat.le_sub_of_add_le hsm
  have hgate : p (r m * m) ≤ r m + A (t m) := by
    apply hbase (r m) (t m) hrm hcap
    · exact (Nat.le_mul_of_pos_left _ hB).trans hgap
    · exact Nat.add_le_add_right (Nat.le_succ _) _
    · exact (Nat.sub_add_cancel (by omega : u m ≤ h (t m))).le
  have hh' : B * h (t m) ≤ (B+1) * r m := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : u m ≤ h (t m))]
    rw [Nat.mul_add, Nat.add_mul B, one_mul]
    exact Nat.add_le_add_left hgap _
  exact ⟨t m, htlarge, sharp_bound a b B (q m) (r m) _ _ _ _ hB (ratio_four a b hab)
    hrm hrem hg hgate (square_pad B _ _ hB hnear') hh'⟩

end Cslib.Communication.Hierarchy.AM
