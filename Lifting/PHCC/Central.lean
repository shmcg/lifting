module

public import Lifting.PHCC.Influence
public import Lifting.PHCC.Lower
public import Lifting.PHCC.Polynomial

@[expose] public section

/-!
# Logarithmic depth for symmetric lifts

Split the coordinates into two blocks. Guess the weight j in the first block,
verify this guess, and compute the shifted profile F(j + ·) in the other block.
-/

namespace PHCC
open Filter Finset

private def blockWeight {X Y : Type} {n : ℕ} (g : X → Y → Bool)
    (S : Finset (Fin n)) (x : Fin n → X) (y : Fin n → Y) : ℕ :=
  ∑ i ∈ S, (g (x i) (y i)).toNat

private theorem blockSpace {X Y : Type} [Fintype X] {n W : ℕ}
    (g : X → Y → Bool) (hX : Fintype.card X ≤ W) (hn : n+1 ≤ W) (hw : 2 ≤ W)
    (k : ℕ) (S : Finset (Fin n)) (hS : #S ≤ 2^k) (F : ℕ → Bool) :
    RC 0 W (3+4*k) (fun x y => F (blockWeight g S x y)) := by
  induction k generalizing S F with
  | zero =>
    rw [pow_zero] at hS
    by_cases h : #S = 0
    · rw [card_eq_zero.mp h]
      simpa [blockWeight] using
        (Upper.constant (p:=0) (W:=W) (d:=3) (A:=Fin n → X) (B:=Fin n → Y) (F 0))
    · obtain ⟨i,rfl⟩ := card_eq_one.mp (show #S = 1 by omega)
      simpa [blockWeight] using Upper.localMessage (p := 0) hX (fun x : Fin n → X => x i)
        (fun a (y : Fin n → Y) => F (g a (y i)).toNat)
  | succ k ih =>
    rw [pow_succ] at hS
    obtain ⟨B,hB,hcard⟩ := exists_subset_card_eq (min_le_right (2^k) #S)
    let A := S \ B
    have ha : #A ≤ 2^k := by
      rw [show A = S \ B from rfl,card_sdiff_of_subset hB,hcard]
      omega
    have hb : #B ≤ 2^k := hcard.trans_le (min_le_left _ _)
    let part (j : Fin (n+1)) (x : Fin n → X) (y : Fin n → Y) :=
      decide (blockWeight g A x y = j.val) && F (j.val + blockWeight g B x y)
    have hpart (j : Fin (n+1)) : RC 0 W (3+4*k+1) (part j) :=
      Upper.both hw (ih A ha (fun t => decide (t = j.val))) (ih B hb (fun t => F (j.val+t)))
    have h := Upper.anyOf (by simpa using hn : Fintype.card (Fin (n+1)) ≤ W) part hpart
    rw [show 3+4*(k+1) = 3+4*k+1+3 by omega]
    convert h using 1
    funext x y
    have hadd : blockWeight g A x y + blockWeight g B x y = blockWeight g S x y :=
      sum_sdiff hB
    have hbound : blockWeight g A x y ≤ n := by
      unfold blockWeight
      calc
        _ ≤ ∑ _ ∈ A, 1 := sum_le_sum (fun i _ => by cases g (x i) (y i) <;> decide)
        _ = #A := by simp
        _ ≤ n := by simpa using card_le_univ A
    apply Bool.eq_iff_iff.mpr
    simp only [part,decide_eq_true_eq,Bool.and_eq_true]
    constructor
    · intro hx
      exact ⟨⟨_,Nat.lt_succ_of_le hbound⟩, rfl, hadd.symm ▸ hx⟩
    · rintro ⟨j,hj,hf⟩
      rw [← hadd,hj]
      exact hf

/-- Arbitrary symmetric lifts have logarithmic depth and polynomial fan-in. -/
theorem space_upper {X Y : Type} [Fintype X] (g : X → Y → Bool) (F : ℕ → ℕ → Bool) :
    ∃ d b : ℕ → ℕ, PL d ∧ PL b ∧
      ∀ᶠ n in atTop, RC 0 (2^(b n)) (d n) (Lift g (F n) n) := by
  refine ⟨_, _, (PL.const 3).add ((PL.const 4).mul PL.base), PL.base, ?_⟩
  filter_upwards [eventually_ge_atTop (Fintype.card X + 2)] with n hn
  have hpow : n < 2^(Nat.log 2 n + 2) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  exact blockSpace (W := 2^(Nat.log 2 n + 2)) g (by omega) (by omega) (by omega)
    (Nat.log 2 n + 2) (univ : Finset (Fin n)) (by simpa using hpow.le) (F n)

end PHCC

/-!
# The sensitivity criterion for a short central period

For a profile with no jumps in the middle, bound every binomial coefficient
that occurs in the sensitivity sum by a power of the input length. Conversely,
a single jump at distance at least u from both ends contributes at least 4^u
to the sensitivity after multiplying by 2^n.
-/

namespace PHCC

open Filter Finset

namespace Influence

variable {F : ℕ → Bool} {s n u : ℕ}

/-- Only the first and last u layers can contribute to the sum. -/
private theorem layers_of_central (hn : s ≤ n) (h : Central F n u s) :
    layerSum F n s ≤ (n+2)^(u+1) := by
  have hterm (j : ℕ) (hj : j ∈ jumps F n s) : (n-s).choose j ≤ (n+2)^u := by
    obtain ⟨hj, hne⟩ := mem_filter.mp hj
    have hj' : j ≤ n-s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsmall (k : ℕ) (hk : k ≤ u) : (n-s).choose k ≤ (n+2)^u :=
      (Nat.choose_le_pow (n-s) k).trans
        ((Nat.pow_le_pow_left (show n-s ≤ n+2 by omega) k).trans
          (Nat.pow_le_pow_right (by omega) hk))
    by_cases hju : j < u
    · exact hsmall j hju.le
    · have hright : ¬ j + s + u ≤ n := fun hjn => hne (h j (by omega) hjn)
      rw [← Nat.choose_symm hj']
      exact hsmall _ (by omega)
  have hcard : #(jumps F n s) ≤ n+2 := by
    unfold jumps
    exact (card_filter_le _ _).trans (by rw [card_range]; omega)
  unfold layerSum
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [smul_eq_mul, Nat.pow_succ']
  exact Nat.mul_le_mul_right _ hcard

/-- A central period bounds the scaled sensitivity uniformly in the profile. -/
theorem sensitivity_bound_of_central (hs : s = 1 ∨ s = 2) (hn : s ≤ n)
    (h : Central F n u s) :
    (2:ℚ)^n * sensitivity F n s ≤ ((n:ℚ)+2)^(u+3) := by
  have hnat : 2*n*layerSum F n s ≤ (n+2)^(u+3) := by
    calc
      _ ≤ (n+2)^2 * (n+2)^(u+1) :=
        Nat.mul_le_mul (by nlinarith) (layers_of_central hn h)
      _ = _ := by rw [← Nat.pow_add, show 2 + (u+1) = u+3 by omega]
  rw [sensitivity_eq F hs hn]
  exact_mod_cast hnat

/-- A jump with at least u layers on either side witnesses a large
binomial coefficient in the sensitivity sum. -/
theorem central_of_sensitivity_bound (hs : s = 1 ∨ s = 2) (hn : s ≤ n) (hu : 0 < u)
    (h : (2:ℚ)^n * sensitivity F n s < (4:ℚ)^u) :
    Central F n u s := by
  intro j hj hj'
  by_contra hne
  have hmem : j ∈ jumps F n s := mem_filter.mpr ⟨mem_range.mpr (by omega), hne⟩
  have hsum : u.centralBinom ≤ layerSum F n s := by
    calc
      _ ≤ (u+j).choose u := Nat.choose_le_choose u (by omega : 2*u ≤ u+j)
      _ = (u+j).choose j := Nat.choose_symm_add
      _ ≤ (n-s).choose j := Nat.choose_le_choose j (by omega)
      _ ≤ _ := single_le_sum (f := fun i => (n-s).choose i)
        (fun _ _ => Nat.zero_le _) hmem
  have hnat : 4^u ≤ 2*n*layerSum F n s :=
    (Nat.four_pow_le_two_mul_self_mul_centralBinom u hu).trans
      (Nat.mul_le_mul (by omega) hsum)
  rw [sensitivity_eq F hs hn] at h
  apply h.not_ge
  exact_mod_cast hnat

end Influence

/-- The scaled sensitivity is quasipolynomial exactly when the profile
is s-periodic outside polylogarithmically many layers at either end. -/
theorem shortPeriod_iff_sensitivity (F : ℕ → ℕ → Bool) {s : ℕ} (hs : s = 1 ∨ s = 2) :
    ShortPeriod F s ↔ ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop,
      (2:ℚ)^n * Influence.sensitivity (F n) n s ≤ (2:ℚ)^(b n) := by
  constructor
  · rintro ⟨u, hu, hcentral⟩
    obtain ⟨b, hb, hexp⟩ := (hu.add (PL.const 3)).exponential 0
    refine ⟨b, hb, ?_⟩
    filter_upwards [hcentral, hexp, eventually_ge_atTop s] with n hc he hn
    refine (Influence.sensitivity_bound_of_central hs hn hc).trans ?_
    exact_mod_cast he
  · rintro ⟨b, hb, hbound⟩
    refine ⟨_, hb.add (PL.const 1), ?_⟩
    filter_upwards [hbound, eventually_ge_atTop s] with n h hn
    refine Influence.central_of_sensitivity_bound hs hn (Nat.succ_pos _) (h.trans_lt ?_)
    have hpow : (2:ℕ)^(b n) < 4^(b n + 1) :=
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (b n))).trans_le
        (Nat.pow_le_pow_left (by decide) _)
    exact_mod_cast hpow

end PHCC

/-!
# Classification of symmetric lifts
Geometry is an explicit hypothesis throughout the lower bounds.
The upper bounds use no geometric input.
-/
namespace PHCC
open Filter
variable {X Y : Type} [Fintype X] {g : X → Y → Bool} {s p : ℕ}

theorem modular_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (F : ℕ → ℕ → Bool) : QRect p g F ↔ PrimePeriod F s p := by
  refine ⟨mod_necessary hg hs hx hp geo, ?_⟩
  rintro ⟨u,a,hu,ha,hc⟩
  obtain ⟨b,hb,hw⟩ := ((hu.add ((PL.const 2).mul ha)).add (PL.const 2)).exponential
    (p+Fintype.card X)
  refine ⟨24,b,hb,?_⟩
  filter_upwards [hw,hc] with n h1 h2
  apply (rc_upper g (F n) (p:=p) hs hx.mp (.inr ⟨hp,a n,rfl⟩) h2).widen
  simpa only [Nat.add_assoc] using h1

theorem ph_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) : QRect 0 g F ↔ ShortPeriod F s := by
  refine ⟨ph_necessary hg hs hx geo2 geo3, ?_⟩
  rintro ⟨u,hu,hc⟩
  exact poly_to_q (poly_upper g F hs hx.mp u hu hc)

theorem polynomial_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) : PolyRect 0 g F ↔ ShortPeriod F s := by
  refine ⟨fun h => ph_necessary hg hs hx geo2 geo3 (poly_to_q h), ?_⟩
  rintro ⟨u,hu,hc⟩
  exact poly_upper g F hs hx.mp u hu hc

theorem sensitivity_classification (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    QRect 0 g F ↔ ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop,
      (2:ℚ)^n * Influence.sensitivity (F n) n s ≤ (2:ℚ)^(b n) :=
  (ph_classification hg hs hx geo2 geo3 F).trans (shortPeriod_iff_sensitivity F hs)

abbrev Language := (n : ℕ) → Bits n → Bits n → Bool

def PHcc : Set Language := { L | ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧
  ∀ᶠ n in atTop, RC 0 (2^(b n)) d (L n) }

def PSPACEcc : Set Language := { L | ∃ d b : ℕ → ℕ, PL d ∧ PL b ∧
  ∀ᶠ n in atTop, RC 0 (2^(b n)) (d n) (L n) }

def intersection (F : ℕ → ℕ → Bool) : Language := fun n => Lift Bool.and (F n) n

theorem intersection_iff (geo2 : Geometry 2) (geo3 : Geometry 3) (F : ℕ → ℕ → Bool) :
    intersection F ∈ PHcc ↔ ShortPeriod F 1 :=
  ph_classification and_dep (.inl rfl) and_type geo2 geo3 F

theorem central_change (geo2 : Geometry 2) (geo3 : Geometry 3) (F : ℕ → ℕ → Bool)
    (hjump : ∀ n, 6 ≤ n → ∃ j, j+1 ≥ n/2 ∧ j ≤ n/2 ∧ F n j ≠ F n (j+1)) :
    intersection F ∈ PSPACEcc \ PHcc := by
  refine ⟨space_upper Bool.and F, ?_⟩
  intro h
  obtain ⟨u,hu,hc⟩ := (intersection_iff geo2 geo3 F).mp h
  obtain ⟨n,hn,hu',h⟩ :=
    ((eventually_ge_atTop 6).and ((((PL.const 4).mul hu).small).and hc)).exists
  obtain ⟨j,hj,hj',hne⟩ := hjump n hn
  exact hne (h j (by omega) (by omega))

def IP : Language := intersection (fun _ j => decide (j%2 = 1))
def Majority : Language := intersection (fun n j => decide ((n+1)/2 ≤ j))
def Middle : Language := intersection (fun n j => decide (j = n/2))

theorem inner_product (geo2 : Geometry 2) (geo3 : Geometry 3) : IP ∈ PSPACEcc \ PHcc := by
  apply central_change geo2 geo3
  intro n hn
  refine ⟨n/2, by omega, le_rfl, ?_⟩
  simp; omega

theorem majority (geo2 : Geometry 2) (geo3 : Geometry 3) : Majority ∈ PSPACEcc \ PHcc := by
  apply central_change geo2 geo3
  intro n hn
  refine ⟨(n+1)/2-1,by omega,by omega,?_⟩
  simp; omega

theorem middle (geo2 : Geometry 2) (geo3 : Geometry 3) : Middle ∈ PSPACEcc \ PHcc := by
  apply central_change geo2 geo3
  intro n hn
  refine ⟨n/2,by omega,le_rfl,?_⟩
  simp

theorem strict_separation (geo2 : Geometry 2) (geo3 : Geometry 3) : PHcc ⊂ PSPACEcc := by
  constructor
  · rintro L ⟨d,b,hb,hc⟩
    exact ⟨_,b,PL.const d,hb,hc⟩
  · intro h
    exact (inner_product geo2 geo3).2 (h (inner_product geo2 geo3).1)

end PHCC
