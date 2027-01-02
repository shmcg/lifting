module

public import Lifting.PHCC.ModCount

@[expose] public section

/-!
# Rectangle and query circuits from a central period

A weight is represented by its residue and the two threshold profiles, one
counting ones and one counting zeros. All information outside the central
interval is exact. The two circuit models share the same test for membership in a weight class.
-/

namespace PHCC
namespace Upper

open Finset

variable {A B X Y : Type} {p W d n u s q : ℕ}

theorem up {f : A → B → Bool} {e : ℕ} (h : RC p W d f) (he : d ≤ e) :
    RC p W e f := by
  induction e, he using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact RC.pad ih

theorem constant (b : Bool) : RC p W d (fun (_ : A) (_ : B) => b) := by
  simpa using (RC.rect (p := p) (W := W) d (fun _ : A => b) (fun _ : B => true))

theorem both {f g : A → B → Bool} (hw : 2 ≤ W)
    (hf : RC p W d f) (hg : RC p W d g) :
    RC p W (d+1) (fun x y => f x y && g x y) := by
  let z := fun i : Bool => if i then f else g
  have hz : ∀ i, RC p W d (z i) := by
    intro i
    cases i
    · exact hg
    · exact hf
  have h := RC.conj (by simpa using hw : Fintype.card Bool ≤ W) z hz
  convert h using 1
  funext x y
  simp [z, and_comm]

theorem anyOf {ι : Type} [Fintype ι] (hw : Fintype.card ι ≤ W)
    (f : ι → A → B → Bool) (hf : ∀ i, RC p W d (f i)) :
    RC p W (d+3) (fun x y => decide (∃ i, f i x y = true)) := by
  have h := RC.neg (RC.conj hw (fun i x y => !(f i x y)) (fun i => RC.neg (hf i)))
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp

theorem test {f : A → B → Bool} (hf : RC p W d f) (b : Bool) :
    RC p W (d+1) (fun x y => decide (f x y = b)) := by
  cases b
  · simpa using RC.neg hf
  · simpa using RC.pad hf

/-- A function of a short local message and the other input uses one
rectangle per possible message. -/
theorem localMessage [Fintype X] (hw : Fintype.card X ≤ W)
    (a : A → X) (v : X → B → Bool) :
    RC p W 3 (fun x y => v (a x) y) := by
  classical
  have h := anyOf (p := p) (d := 0) hw (fun i x y => decide (a x = i) && v i y)
    (fun i => RC.rect 0 (fun x => decide (a x = i)) (v i))
  convert h using 1
  funext x y
  simp

theorem coordinate [Fintype X] (hw : Fintype.card X ≤ W)
    (g : X → Y → Bool) (i : Fin n) :
    RC p W 3 (fun (x : Fin n → X) (y : Fin n → Y) => g (x i) (y i)) :=
  localMessage hw (fun x : Fin n → X => x i) (fun a (y : Fin n → Y) => g a (y i))

theorem weight_card (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) :
    gadgetWeight g x y = #(univ.filter fun i => g (x i) (y i) = true) := by
  rw [gadgetWeight, card_filter]
  refine sum_congr rfl fun i _ => ?_
  cases g (x i) (y i) <;> rfl

theorem weight_bound (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) :
    gadgetWeight g x y ≤ n := by
  rw [weight_card]
  simpa using card_le_univ (univ.filter fun i => g (x i) (y i) = true)

theorem weight_neg (g : X → Y → Bool) (x : Fin n → X) (y : Fin n → Y) :
    gadgetWeight (fun a b => !(g a b)) x y = n - gadgetWeight g x y := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => g (x i) (y i) = true)
  simp at h
  rw [weight_card, weight_card]
  simp
  omega

/-- Certify a threshold by guessing a set of coordinates that are all one. -/
private theorem threshold [Fintype X] (g : X → Y → Bool)
    (hx : Fintype.card X ≤ W) (hn : n ≤ W) (k : ℕ) (hw : n^k ≤ W) :
    RC p W 7 (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (k ≤ gadgetWeight g x y)) := by
  let T := (univ : Finset (Fin n)).powersetCard k
  have ht : Fintype.card ↥T ≤ W := by
    rw [Fintype.card_coe, show T = _ from rfl, card_powersetCard, card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow n k).trans hw
  let f := fun (S : ↥T) (x : Fin n → X) (y : Fin n → Y) =>
    decide (∀ i : ↥S.val, g (x i.val) (y i.val) = true)
  have hf : ∀ S, RC p W 4 (f S) := by
    intro S
    have hs : Fintype.card ↥S.val ≤ W := by
      rw [Fintype.card_coe]
      exact (card_le_univ S.val).trans (by simpa using hn)
    exact RC.conj hs (fun i (x : Fin n → X) (y : Fin n → Y) => g (x i.val) (y i.val)) (fun i => coordinate hx g i.val)
  have h := anyOf ht f hf
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, weight_card, f]
  constructor
  · intro hk
    obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq hk
    exact ⟨⟨S, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩,
      fun i => (mem_filter.mp (hsub i.property)).2⟩
  · rintro ⟨S, hs⟩
    have hcard := (mem_powersetCard.mp S.property).2
    rw [← hcard]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hs ⟨i,hi⟩⟩

/-- Agreement on all threshold tests up to and including u. -/
private def agrees (u w z : ℕ) : Bool :=
  decide (∀ k : Fin (u+1), decide (k.val ≤ w) = decide (k.val ≤ z))

private theorem profile (w : A → B → ℕ) (hu : u+1 ≤ W)
    (ht : ∀ k ≤ u, RC p W d (fun x y => decide (k ≤ w x y))) (z : ℕ) :
    RC p W (d+2) (fun x y => agrees u (w x y) z) := by
  have h := RC.conj (by simpa using hu : Fintype.card (Fin (u+1)) ≤ W)
    (fun k x y => decide (decide (k.val ≤ w x y) = decide (k.val ≤ z)))
    (fun k => test (ht k.val (by omega)) _)
  convert h using 1
  funext x y
  simp [agrees]

private theorem agrees_iff {w z : ℕ} :
    agrees u w z = true ↔ w = z ∨ (u ≤ w ∧ u ≤ z) := by
  simp only [agrees, decide_eq_true_eq, decide_eq_decide]
  constructor
  · intro h
    by_cases hw : w < u
    · have h₁ := h ⟨w+1, by omega⟩
      have h₂ := h ⟨w, by omega⟩
      simp only at h₁ h₂
      omega
    by_cases hz : z < u
    · have h₁ := h ⟨z+1, by omega⟩
      have h₂ := h ⟨z, by omega⟩
      simp only at h₁ h₂
      omega
    omega
  · intro h k
    omega

/-- The parity of a sum of XORs is determined by the two local parities. -/
private theorem xor_sum (a b : Fin n → Bool) (S : Finset (Fin n)) :
    (∑ i ∈ S, (a i ^^ b i).toNat) ≡
      (∑ i ∈ S, (a i).toNat) + (∑ i ∈ S, (b i).toNat) [MOD 2] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi, Nat.add_add_add_comm]
    exact Nat.ModEq.add (by cases a i <;> cases b i <;> decide) ih

private theorem parity (g : X → Y → Bool) (hg : IsXorGadget g)
    (hW : 2 ≤ W) (z : ℕ) :
    RC p W 3 (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (gadgetWeight g x y % 2 = z % 2)) := by
  obtain ⟨a, b, hab⟩ := hg
  let msg := fun x : Fin n → X =>
    (⟨(∑ i, (a (x i)).toNat) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
  let v := fun (k : Fin 2) (y : Fin n → Y) =>
    decide ((k.val + ∑ i, (b (y i)).toNat) % 2 = z % 2)
  have h := localMessage (p := p) (by simpa using hW : Fintype.card (Fin 2) ≤ W) msg v
  convert h using 1
  funext x y
  have hsum := xor_sum (fun i => a (x i)) (fun i => b (y i)) univ
  simp only [Nat.ModEq] at hsum
  simp only [gadgetWeight, hab, hsum, v, msg, Nat.mod_add_mod]

private theorem equalOnCenter (F : ℕ → Bool) (hc : Central F n u q)
    {w z : ℕ} (hw : u ≤ w) (hz : z + u ≤ n) (hle : w ≤ z)
    (he : w ≡ z [MOD q]) : F w = F z := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp he
  have heq : z = w + q * k := by omega
  rw [heq] at hz ⊢
  clear heq he hk hle
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hz ⊢
    exact (ih (by omega)).trans (hc _ (by omega) hz)

private def sameClass (n u q w z : ℕ) : Bool :=
  (agrees u w z && agrees u (n-w) (n-z)) && decide (w % q = z % q)

private theorem sameClass_refl (w : ℕ) : sameClass n u q w w = true := by
  simp [sameClass, agrees]

private theorem sameClass_sound (F : ℕ → Bool) (hc : Central F n u q)
    {w z : ℕ} (hw : w ≤ n) (hz : z ≤ n) (h : sameClass n u q w z = true) :
    F w = F z := by
  simp only [sameClass, Bool.and_eq_true, agrees_iff, decide_eq_true_eq] at h
  rcases h with ⟨⟨hl, hr⟩, hm⟩
  by_cases he : w = z
  · rw [he]
  rcases le_total w z with hle | hle
  · exact equalOnCenter F hc (by omega) (by omega) hle hm
  · exact (equalOnCenter F hc (by omega) (by omega) hle hm.symm).symm

/-- Synthesize a function from its residue test and both threshold profiles. -/
private theorem assemble (g : X → Y → Bool) (F : ℕ → Bool)
    (hc : Central F n u q) (hn : n+1 ≤ W) (hu : u+1 ≤ W) (hW : 2 ≤ W)
    (ht : ∀ k ≤ u, RC p W d (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (k ≤ gadgetWeight g x y)))
    (hz : ∀ k ≤ u, RC p W d (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (k ≤ n - gadgetWeight g x y)))
    (hr : ∀ z : ℕ, RC p W (d+3) (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (gadgetWeight g x y % q = z % q))) :
    RC p W (d+8) (Lift g F n) := by
  let f := fun (z : Fin (n+1)) (x : Fin n → X) (y : Fin n → Y) =>
    sameClass n u q (gadgetWeight g x y) z.val && F z.val
  have hf : ∀ z, RC p W (d+5) (f z) := by
    intro z
    have hl := profile (fun (x : Fin n → X) (y : Fin n → Y) => gadgetWeight g x y) hu ht z.val
    have hh := profile (fun (x : Fin n → X) (y : Fin n → Y) => n - gadgetWeight g x y)
      hu hz (n - z.val)
    exact both hW (both hW (both hW hl hh) (hr z.val)) (constant (F z.val))
  have h := anyOf (by simpa using hn : Fintype.card (Fin (n+1)) ≤ W) f hf
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [Lift, f, decide_eq_true_eq, Bool.and_eq_true]
  have hw := weight_bound g x y
  constructor
  · intro hwF
    exact ⟨⟨_, Nat.lt_succ_of_le hw⟩, sameClass_refl _, hwF⟩
  · rintro ⟨z, hz, hzF⟩
    exact (sameClass_sound F hc hw (Nat.le_of_lt_succ z.isLt) hz).trans hzF

private theorem freeResidue (g : X → Y → Bool) (hs : s = 1 ∨ s = 2)
    (hg : s = 2 → IsXorGadget g) (hW : 2 ≤ W) (z : ℕ) :
    RC p W 3 (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (gadgetWeight g x y % s = z % s)) := by
  rcases hs with rfl | rfl
  · convert (constant (p := p) (W := W) (d := 3) (A := Fin n → X) (B := Fin n → Y) true) using 1
    funext x y
    simp [Nat.mod_one]
  · exact parity g (hg rfl) hW z

end Upper

open Upper

/-- Non-modular synthesis with an arbitrary implementation of the two tails. -/
theorem rc_upper_tests {X Y : Type} (g : X → Y → Bool) (F : ℕ → Bool)
    {n u s W D : ℕ} (hs : s = 1 ∨ s = 2) (hg : s = 2 → IsXorGadget g)
    (hc : Central F n u s) (hw : n+u+2 ≤ W)
    (ht : ∀ k ≤ u, RC 0 W D (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (k ≤ gadgetWeight g x y)))
    (hz : ∀ k ≤ u, RC 0 W D (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (k ≤ n - gadgetWeight g x y))) :
    RC 0 W (D+8) (Lift g F n) := by
  refine assemble g F hc (by omega) (by omega) (by omega) ht hz ?_
  intro z
  exact up (freeResidue g hs hg (by omega) z) (by omega)

namespace Upper

variable {X Y : Type} [Fintype X] {n p W a q s : ℕ}

private theorem primePower (g : X → Y → Bool) (hp : p.Prime)
    (hx : Fintype.card X ≤ W) (hw : (n+p+2)^(p^a+1) ≤ W) (z : ℕ) :
    RC p W 6 (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (gadgetWeight g x y % p^a = z % p^a)) :=
  rc_modpow hp (fun i (x : Fin n → X) (y : Fin n → Y) => g (x i) (y i))
    (fun i => coordinate hx g i) hw z

/-- In characteristic two use one extra binary digit. For an odd prime
the free XOR parity supplies the coprime factor in the period. -/
private theorem residue (g : X → Y → Bool) (hs : s = 1 ∨ s = 2)
    (hg : s = 2 → IsXorGadget g)
    (hq : q = 1 ∨ (p.Prime ∧ ∃ a : ℕ, q = p^a))
    (hx : Fintype.card X ≤ W) (hW : 2 ≤ W)
    (hw : (n+p+2)^(2*q+1) ≤ W) (z : ℕ) :
    RC p W 7 (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (gadgetWeight g x y % (s*q) = z % (s*q))) := by
  rcases hq with rfl | ⟨hp, a, rfl⟩
  · rw [Nat.mul_one]
    exact up (freeResidue g hs hg hW z) (by decide)
  have hw' : (n+p+2)^(p^a+1) ≤ W :=
    (Nat.pow_le_pow_right (by omega : 0 < n+p+2) (by omega : p^a+1 ≤ 2*p^a+1)).trans hw
  rcases hs with rfl | rfl
  · rw [Nat.one_mul]
    exact RC.pad (primePower g hp hx hw' z)
  by_cases he : p = 2
  · subst p
    rw [← pow_succ'] at hw ⊢
    exact RC.pad (primePower g hp hx hw z)
  have hpar := up (parity (n := n) (p := p) g (hg rfl) hW z) (by decide : 3 ≤ 6)
  have h := both hW hpar (primePower g hp hx hw' z)
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hcop := ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm he)).pow_right a
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).symm

end Upper

/-- Finite positive direction for ordinary and prime-modular rectangle
circuits. Taking p = 0 and q = 1 excludes modular gates entirely. -/
theorem rc_upper {X Y : Type} [Fintype X] (g : X → Y → Bool) (F : ℕ → Bool)
    {n u s q p : ℕ} (hs : s = 1 ∨ s = 2) (hg : s = 2 → IsXorGadget g)
    (hq : q = 1 ∨ (p.Prime ∧ ∃ a : ℕ, q = p^a))
    (hc : Central F n u (s*q)) :
    RC p ((n + p + Fintype.card X + 2)^(u+2*q+2)) 24 (Lift g F n) := by
  let B := n + p + Fintype.card X + 2
  let W := B ^ (u+2*q+2)
  have hB : 2 ≤ B := by unfold B; omega
  have hBW : B ≤ W := Nat.le_self_pow (by omega : u+2*q+2 ≠ 0) B
  have hx : Fintype.card X ≤ W := (by unfold B; omega : Fintype.card X ≤ B).trans hBW
  have hn : n + 1 ≤ W := (by unfold B; omega : n + 1 ≤ B).trans hBW
  have hu : u+1 ≤ W := (Nat.lt_two_pow_self (n := u)).trans_le
    ((Nat.pow_le_pow_left hB u).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hw : (n+p+2)^(2*q+1) ≤ W :=
    (Nat.pow_le_pow_left (by unfold B; omega : n+p+2 ≤ B) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have ht : ∀ k ≤ u, n^k ≤ W := fun k hk =>
    (Nat.pow_le_pow_left (by unfold B; omega : n ≤ B) k).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hW := hB.trans hBW
  refine up (assemble (d := 7) (p := p) g F hc hn hu hW ?_ ?_ ?_) (by decide)
  · intro k hk
    exact threshold g hx (by omega) k (ht k hk)
  · intro k hk
    have h := threshold (p := p) (fun a b => !(g a b)) hx (by omega : n ≤ W) k (ht k hk)
    simp_rw [weight_neg g] at h
    exact h
  · intro z
    exact up (residue g hs hg hq hx hW hw z) (by decide)

end PHCC

namespace PHCC
namespace QC

open Finset
open Upper (agrees sameClass sameClass_refl sameClass_sound)
variable {p W d n u q : ℕ}

private theorem profile (w : (Fin n → Bool) → ℕ) (hu : u+1 ≤ W)
    (ht : ∀ k ≤ u, QC p W d (fun x => decide (k ≤ w x))) (z : ℕ) :
    QC p W (d+2) (fun x => agrees u (w x) z) := by
  have h := QC.conj (by simpa using hu : Fintype.card (Fin (u+1)) ≤ W)
    (fun k x => decide (decide (k.val ≤ w x) = decide (k.val ≤ z)))
    (fun k => test (ht k.val (by omega)) _)
  convert h using 1
  funext x
  simp [agrees]

/-- Synthesize a function from its residue test and both threshold profiles. -/
theorem assemble (F : ℕ → Bool)
    (hc : Central F n u q) (hn : n+1 ≤ W) (hu : u+1 ≤ W) (hW : 2 ≤ W)
    (ht : ∀ k ≤ u, QC p W d (fun (x : Fin n → Bool) =>
      decide (k ≤ (∑ i, (x i).toNat))))
    (hz : ∀ k ≤ u, QC p W d (fun (x : Fin n → Bool) =>
      decide (k ≤ n - (∑ i, (x i).toNat))))
    (hr : ∀ z : ℕ, QC p W (d+3) (fun (x : Fin n → Bool) =>
      decide ((∑ i, (x i).toNat) % q = z % q))) :
    QC p W (d+8) (queryLift F n) := by
  let f := fun (z : Fin (n+1)) (x : Fin n → Bool) =>
    sameClass n u q ((∑ i, (x i).toNat)) z.val && F z.val
  have hf : ∀ z, QC p W (d+5) (f z) := by
    intro z
    have hl := profile (fun (x : Fin n → Bool) => (∑ i, (x i).toNat)) hu ht z.val
    have hh := profile (fun (x : Fin n → Bool) => n - (∑ i, (x i).toNat))
      hu hz (n - z.val)
    exact both hW (both hW (both hW hl hh) (hr z.val)) (QC.const (d+4) (F z.val))
  have h := anyOf (by simpa using hn : Fintype.card (Fin (n+1)) ≤ W) f hf
  convert h using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [queryLift, f, decide_eq_true_eq, Bool.and_eq_true]
  have hw : (∑ i, (x i).toNat) ≤ n := by
    rw [weight_card]
    simpa using card_le_univ (univ.filter fun i => x i = true)
  constructor
  · intro hwF
    exact ⟨⟨_, Nat.lt_succ_of_le hw⟩, sameClass_refl _, hwF⟩
  · rintro ⟨z, hz, hzF⟩
    exact (sameClass_sound F hc hw (Nat.le_of_lt_succ z.isLt) hz).trans hzF

end QC

/-- Period-one synthesis with arbitrary implementations of both tails. -/
theorem qc_upper_tests (F : ℕ → Bool) {n u W D : ℕ} (hc : Central F n u 1)
    (hw : n+u+2 ≤ W)
    (ht : ∀ k ≤ u, QC 0 W D (fun x : Fin n → Bool => decide (k ≤ ∑ i, (x i).toNat)))
    (hz : ∀ k ≤ u, QC 0 W D (fun x : Fin n → Bool => decide (k ≤ n - ∑ i, (x i).toNat))) :
    QC 0 W (D+8) (queryLift F n) := by
  refine QC.assemble F hc (by omega) (by omega) (by omega) ht hz ?_
  intro z
  convert (QC.const (p := 0) (W := W) (n := n) (D+3) true) using 1
  funext x
  simp [Nat.mod_one]

end PHCC

/-!
# Symmetric query circuits with a prime-power central period

The construction uses only coordinate input gates, never rectangles.
The two tails use small subsets of positions. The middle uses digit
tests on the ordinary Hamming weight.
-/

namespace PHCC
namespace QC
open Finset

theorem widen {n p W W' d : ℕ} {f : (Fin n → Bool) → Bool}
    (h : QC p W d f) (hw : W ≤ W') : QC p W' d f := by
  induction h with
  | input d i => exact .input d i
  | const d b => exact .const d b
  | neg _ ih => exact .neg ih
  | conj h f _ ih => exact .conj (h.trans hw) f ih
  | modp h hp f _ ih => exact .modp (h.trans hw) hp f ih
  | pad _ ih => exact .pad ih

theorem allow {n p W d : ℕ} {f : (Fin n → Bool) → Bool}
    (h : QC 0 W d f) : QC p W d f := by
  induction h with
  | input d i => exact .input d i
  | const d b => exact .const d b
  | neg _ ih => exact .neg ih
  | conj h f _ ih => exact .conj h f ih
  | modp _ hp _ _ _ => exact (hp rfl).elim
  | pad _ ih => exact .pad ih

/-- A threshold of input literals as a disjunction over witnesses. -/
private theorem literalThreshold {n p W : ℕ}
    (f : Fin n → (Fin n → Bool) → Bool) (hf : ∀ i, QC p W 1 (f i))
    (hn : n ≤ W) (k : ℕ) (hw : n^k ≤ W) :
    QC p W 5 (fun x => decide (k ≤ ∑ i, (f i x).toNat)) := by
  let T := (univ : Finset (Fin n)).powersetCard k
  have ht : Fintype.card ↥T ≤ W := by
    unfold T
    rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow n k).trans hw
  let g := fun (S : ↥T) (x : Fin n → Bool) =>
    decide (∀ i : ↥S.val, f i.val x = true)
  have hg : ∀ S, QC p W 2 (g S) := by
    intro S
    have hs : Fintype.card ↥S.val ≤ W := by
      rw [Fintype.card_coe]
      exact (card_le_univ S.val).trans (by simpa using hn)
    exact QC.conj hs (fun i => f i.val) (fun i => hf i.val)
  have h := anyOf ht g hg
  convert h using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, weight_card (fun i => f i x), g]
  constructor
  · intro hk
    obtain ⟨S, hsub, hcard⟩ := exists_subset_card_eq hk
    exact ⟨⟨S, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩⟩,
      fun i => (mem_filter.mp (hsub i.property)).2⟩
  · rintro ⟨S, hs⟩
    have hcard := (mem_powersetCard.mp S.property).2
    rw [← hcard]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hs ⟨i,hi⟩⟩

end QC

/-- Ordinary circuit synthesis, with a common depth bound for comparison
with the rectangle model. -/
theorem qc_upper (F : ℕ → Bool) {n u q p : ℕ}
    (hq : q = 1 ∨ (p.Prime ∧ ∃ a : ℕ, q = p^a)) (hc : Central F n u q) :
    QC p ((n+p+2)^(u+q+2)) 24 (queryLift F n) := by
  let W := (n+p+2)^(u+q+2)
  have hB : 2 ≤ n+p+2 := by omega
  have hBW : n+p+2 ≤ W := Nat.le_self_pow (by omega : u+q+2 ≠ 0) _
  have hn : n + 1 ≤ W := by omega
  have hu : u+1 ≤ W := (Nat.lt_two_pow_self (n := u)).trans_le
    ((Nat.pow_le_pow_left hB u).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hw : (n+p+2)^(q+1) ≤ W := Nat.pow_le_pow_right (by omega) (by omega)
  have ht : ∀ k ≤ u, n^k ≤ W := fun k hk =>
    (Nat.pow_le_pow_left (by omega : n ≤ n+p+2) k).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  refine QC.up (QC.assemble (d := 5) (p := p) F hc hn hu (by omega) ?_ ?_ ?_) (by decide)
  · intro k hk
    exact QC.literalThreshold (fun i (x : Fin n → Bool) => x i) (QC.input 1)
      (by omega) k (ht k hk)
  · intro k hk
    have h := QC.literalThreshold (p := p) (fun i (x : Fin n → Bool) => !(x i))
      (fun i => QC.neg (QC.input 0 i)) (by omega) k (ht k hk)
    simp_rw [QC.weight_neg] at h
    exact h
  · intro z
    rcases hq with rfl | ⟨hp, a, rfl⟩
    · convert (QC.const (p := p) (W := W) (n := n) 8 true) using 1
      funext x
      simp [Nat.mod_one]
    · exact qc_modpow hp (fun i (x : Fin n → Bool) => x i) (QC.input 5) hw z

end PHCC
