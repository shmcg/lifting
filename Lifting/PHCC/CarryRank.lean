module

public import Lifting.PHCC.Degree
public import Lifting.PHCC.Rank
public import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section

/-!
# Exact modular indicators on the Boolean cube

For q = p^a the binomial coefficient (z choose q-1), viewed modulo p,
is the indicator of the last residue class modulo q. A constant shift of
the upper argument selects any other residue with the same degree bound.
-/

namespace PHCC

theorem Deg.rename {m n d : ℕ} {K : Type} [CommRing K] {f : Bits m → K}
    (hf : Deg d f) (e : Fin m → Fin n) :
    Deg d (fun x : Bits n => f (fun i => x (e i))) := by
  induction hf with
  | const c => exact Deg.const c
  | var i => exact Deg.var (e i)
  | add _ _ ha hb => exact Deg.add ha hb
  | mul _ _ ha hb => exact Deg.mul ha hb
  | mono h _ ih => exact Deg.mono h ih

theorem Deg.sum {n d : ℕ} {K ι : Type} [CommRing K] [Fintype ι]
    (f : ι → Bits n → K) (hf : ∀ i, Deg d (f i)) :
    Deg d (fun x => ∑ i, f i x) := by
  classical
  suffices hs : ∀ s : Finset ι, Deg d (fun x => ∑ i ∈ s, f i x) from hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Deg.mono (Nat.zero_le d) (Deg.const (n := n) (0 : K))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using Deg.add (hf i) ih

namespace TailMod

/-- Pascal's identity adds a Boolean variable to the upper argument. -/
private theorem choose_deg {K : Type} [CommRing K] {n : ℕ}
    (s : Finset (Fin n)) (c k : ℕ) :
    Deg k (fun x : Bits n => (((∑ i ∈ s, (x i).toNat) + c).choose k : K)) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa using Deg.mono (Nat.zero_le k) (Deg.const (n := n) (c.choose k : K))
  | @insert i s hi ih =>
    cases k with
    | zero => simpa using Deg.const (n := n) (1 : K)
    | succ k =>
      have h := Deg.mul (ih k) (Deg.var i)
      convert Deg.add h (ih (k+1)) using 1
      funext x
      rw [Finset.sum_insert hi, Nat.add_assoc]
      cases x i with
      | false => simp
      | true => simp [Nat.add_comm 1, Nat.choose_succ_succ]

/-- Lucas's theorem discards the digits of z above the first a positions
whenever k has at most a base-p digits. -/
theorem truncate (p : ℕ) [Fact p.Prime] (a z k : ℕ) (hk : k < p^a) :
    z.choose k ≡ (z % p^a).choose k [MOD p] := by
  have hp : p.Prime := Fact.out
  induction a generalizing z k with
  | zero =>
    have h : k = 0 := by simpa using hk
    simp [h, Nat.ModEq]
  | succ a ih =>
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := z) (k := k)).trans ?_
    refine Nat.ModEq.trans ?_
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := z % p^(a+1)) (k := k)).symm
    rw [Nat.pow_succ', Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
    exact Nat.ModEq.mul_left _ (ih _ _ ((Nat.div_lt_iff_lt_mul hp.pos).mpr
      (by rwa [← Nat.pow_succ])))

theorem shifted_residue {q : ℕ} (hq : 0 < q) (z j : ℕ) :
    (z + (q-1-j%q)) % q = q-1 ↔ z % q = j % q := by
  have hj := Nat.mod_lt j hq
  have h : j%q + (q-1-j%q) = q-1 := by omega
  trans (z + (q-1-j%q) ≡ j%q + (q-1-j%q) [MOD q])
  · unfold Nat.ModEq
    rw [h, Nat.mod_eq_of_lt (by omega : q-1 < q)]
  · constructor
    · intro hz
      simpa only [Nat.ModEq, Nat.mod_mod] using Nat.ModEq.add_right_cancel' _ hz
    · intro hz
      apply Nat.ModEq.add_right
      simpa only [Nat.ModEq, Nat.mod_mod] using hz

end TailMod

/-- Any residue indicator modulo a prime power q has exact polynomial
representation of degree at most q-1 on the Boolean cube. -/
theorem deg_mod_indicator_pred (p : ℕ) [Fact p.Prime] (n a j : ℕ) :
    Deg (p^a-1) (fun x : Bits n => if (∑ i, (x i).toNat) % p^a = j % p^a
      then (1 : ZMod p) else 0) := by
  have hp : p.Prime := Fact.out
  have hq : 0 < p^a := pow_pos hp.pos _
  convert TailMod.choose_deg (K := ZMod p) (Finset.univ : Finset (Fin n))
    (p^a - 1 - j % p^a) (p^a - 1) using 1
  funext x
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (TailMod.truncate p a _ _ (by omega))]
  split
  · rename_i h
    rw [(TailMod.shifted_residue hq _ _).mpr h, Nat.choose_self, Nat.cast_one]
  · rename_i h
    have hne := mt (TailMod.shifted_residue hq _ _).mp h
    have hh := Nat.mod_lt ((∑ i, (x i).toNat) + (p^a-1-j%p^a)) hq
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem deg_mod_indicator (p : ℕ) [Fact p.Prime] (n a j : ℕ) :
    Deg (p^a) (fun x : Bits n => if (∑ i, (x i).toNat) % p^a = j % p^a
      then (1 : ZMod p) else 0) :=
  Deg.mono (Nat.sub_le _ _) (deg_mod_indicator_pred p n a j)

end PHCC

namespace PHCC

def BinCost {X Y : Type} [Fintype X] [Fintype Y] (K : Type) [Field K] (d : ℕ)
    (V : X → Y → ℕ) : Prop :=
  ∀ j : ℕ, (Matrix.of fun x y => ((V x y).choose j : K)).rank ≤ 2^(d*j)

open Finset

section Addition

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem bin_const (K : Type) [Field K] (d v : ℕ) :
    BinCost (X:=X) (Y:=Y) K d (fun _ _ => v) := by
  intro j
  have h := rk_rect (fun _ : X => (v.choose j : K)) (fun _ : Y => (1:K))
  simp only [mul_one] at h
  exact h.trans (Nat.one_le_pow _ _ (by decide))

/-- Vandermonde's sum has j+1 terms, each of rank at most 2^(d*j).
The elementary bound j+1 ≤ 2^j charges one extra bit per binomial degree. -/
theorem bin_add (K : Type) [Field K] {d : ℕ} {V W : X → Y → ℕ}
    (hV : BinCost K d V) (hW : BinCost K d W) :
    BinCost K (d+1) (fun x y => V x y + W x y) := by
  intro j
  let U := antidiagonal j
  let A (i : ℕ) : Matrix X Y K := Matrix.of fun x y => ((V x y).choose i : K)
  let B (i : ℕ) : Matrix X Y K := Matrix.of fun x y => ((W x y).choose i : K)
  let C (i : ↥U) := Matrix.of fun x y => A i.val.1 x y * B i.val.2 x y
  have hr (i : ↥U) : (C i).rank ≤ 2^(d*j) := by
    have hi : i.val.1 + i.val.2 = j := mem_antidiagonal.mp i.property
    refine (rk_pointwise_mul (A i.val.1) (B i.val.2)).trans
      ((Nat.mul_le_mul (hV _) (hW _)).trans ?_)
    rw [← pow_add, ← Nat.left_distrib, hi]
  have h := rk_sum C (fun _ => 1) _ hr
  have he : (Matrix.of fun x y => ((V x y + W x y).choose j : K)) =
      (Matrix.of fun x y => ∑ i : ↥U, (1:K) * C i x y) := by
    ext x y
    simp only [Matrix.of_apply, Nat.add_choose_eq, Nat.cast_sum, Nat.cast_mul, one_mul,
      C,A,B]
    exact (sum_coe_sort U (fun i => ((V x y).choose i.1:K)*((W x y).choose i.2:K))).symm
  rw [he]
  apply h.trans
  rw [Fintype.card_coe, Finset.Nat.card_antidiagonal, Nat.succ_mul d j, pow_add, mul_comm (j+1)]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self

private theorem bin_subset (K : Type) [Field K] {n d : ℕ}
    (V : Fin n → X → Y → ℕ) (h : ∀ i, BinCost K d (V i))
    (B : ℕ) (S : Finset (Fin n)) (hn : #S ≤ 2^B) :
    BinCost K (d+B) (fun x y => ∑ i ∈ S, V i x y) := by
  induction B generalizing S with
  | zero =>
    rw [pow_zero] at hn
    by_cases he : #S = 0
    · rw [card_eq_zero.mp he]
      simpa using bin_const (X:=X) (Y:=Y) K d 0
    · obtain ⟨i,rfl⟩ := card_eq_one.mp (show #S = 1 by omega)
      simpa using h i
  | succ B ih =>
    rw [pow_succ] at hn
    obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq (min_le_right (2^B) #S)
    have ha : #(S \ T) ≤ 2^B := by rw [card_sdiff_of_subset hT, hcard]; omega
    have hb : #T ≤ 2^B := hcard.trans_le (min_le_left _ _)
    have hh := bin_add K (ih _ ha) (ih _ hb)
    simp only [sum_sdiff hT] at hh
    exact hh

theorem bin_group (K : Type) [Field K] {n B d : ℕ}
    (V : Fin n → X → Y → ℕ) (hn : n ≤ 2^B) (h : ∀ i, BinCost K d (V i)) :
    BinCost K (d+B) (fun x y => ∑ i, V i x y) :=
  bin_subset K V h B univ (by simpa using hn)

theorem bin_split (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {d : ℕ} {V : X → Y → ℕ} (h : BinCost K d V) :
    BinCost K d (fun x y => V x y % p) ∧ BinCost K (p*d) (fun x y => V x y / p) := by
  have hp := (Fact.out : p.Prime).pos
  constructor
  · intro j
    by_cases hj : j < p
    · have he (x : X) (y : Y) : ((V x y).choose j : K) = ((V x y % p).choose j : K) := by
        apply (CharP.natCast_eq_natCast K p).mpr
        have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=V x y) (k:=j) (p:=p)
        simpa [Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj] using hh
      simp only [← he]
      exact h j
    · have he (x : X) (y : Y) : (V x y % p).choose j = 0 :=
        Nat.choose_eq_zero_of_lt ((Nat.mod_lt _ hp).trans_le (le_of_not_gt hj))
      simp only [he,Nat.cast_zero]
      change (0 : Matrix X Y K).rank ≤ _
      rw [Matrix.rank_zero]
      exact Nat.zero_le _
  · intro j
    have he (x : X) (y : Y) : ((V x y).choose (p*j) : K) = ((V x y / p).choose j : K) := by
      apply (CharP.natCast_eq_natCast K p).mpr
      have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=V x y) (k:=p*j) (p:=p)
      simpa [Nat.mul_div_cancel_left _ hp] using hh
    simp only [← he]
    rw [mul_comm p d, mul_assoc]
    exact h (p*j)

/-- Group consecutive inputs in batches of at most 2^B, allowing empty
batches. In each batch split off one base-p digit. -/
theorem carry_group (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {n n' B d : ℕ} (V : Fin n → X → Y → ℕ) (hn : n ≤ n' * 2^B)
    (h : ∀ i, BinCost K d (V i)) :
    ∃ A U : Fin n' → X → Y → ℕ, (∀ i, BinCost K (d+B) (A i)) ∧
      (∀ i, BinCost K (p*(d+B)) (U i)) ∧ (∀ i x y, A i x y < p) ∧
      ∀ x y, (∑ i, V i x y) = (∑ i, A i x y) + p*(∑ i, U i x y) := by
  have hB : 0 < 2^B := by positivity
  let group (i : Fin n) : Fin n' :=
    ⟨i.val / 2^B,(Nat.div_lt_iff_lt_mul hB).mpr (i.isLt.trans_le hn)⟩
  let batch (j : Fin n') := univ.filter (fun i : Fin n => group i = j)
  have hcard (j : Fin n') : #(batch j) ≤ 2^B := by
    let rem (i : ↥(batch j)) : Fin (2^B) :=
      ⟨i.val.val % 2^B, Nat.mod_lt _ hB⟩
    have hinj : Function.Injective rem := by
      intro a b hab
      have h₁ := (mem_filter.mp a.property).2
      have h₂ := (mem_filter.mp b.property).2
      have hd : a.val.val / 2^B = b.val.val / 2^B :=
        congrArg Fin.val (h₁.trans h₂.symm)
      have hr : a.val.val % 2^B = b.val.val % 2^B := congrArg Fin.val hab
      apply Subtype.ext
      apply Fin.ext
      calc
        _ = _ := (Nat.mod_add_div a.val.val (2^B)).symm
        _ = _ := by rw [hd,hr,Nat.mod_add_div]
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective rem hinj
  let W (j : Fin n') (x : X) (y : Y) := ∑ i ∈ batch j, V i x y
  have hs (j : Fin n') : BinCost K (d+B) (W j) := bin_subset K V h B _ (hcard j)
  refine ⟨fun j x y => W j x y % p, fun j x y => W j x y / p,
    fun j => (bin_split K p (hs j)).1, fun j => (bin_split K p (hs j)).2,
    fun _ _ _ => Nat.mod_lt _ (Fact.out : p.Prime).pos, ?_⟩
  intro x y
  rw [mul_sum,← sum_add_distrib]
  simp only [Nat.mod_add_div]
  exact (sum_fiberwise univ group (fun i => V i x y)).symm

/-- Shift the requested residue into the last residue class and extract
its indicator with a single binomial coefficient. -/
theorem residue_rank (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {d q : ℕ} {V : X → Y → ℕ} (hq : ∃ a, q = p^a) (h : BinCost K d V) (r : ℕ) :
    (Matrix.of fun x y => if V x y % q = r then (1:K) else 0).rank ≤ 2^((d+1)*q) := by
  obtain ⟨a,rfl⟩ := hq
  have hp := (Fact.out : p.Prime).pos
  have hq : 0 < p^a := pow_pos hp _
  by_cases hr : r < p^a
  · let c := p^a-1-r%p^a
    have he (x : X) (y : Y) :
        (if V x y % p^a = r then (1:K) else 0) = ((V x y + c).choose (p^a-1) : K) := by
      have htr := TailMod.truncate p a (V x y + c) (p^a-1) (by omega)
      rw [(CharP.natCast_eq_natCast K p).mpr htr]
      have hs : (V x y + c) % p^a = p^a-1 ↔ V x y % p^a = r := by
        unfold c
        exact (TailMod.shifted_residue hq (V x y) r).trans (by rw [Nat.mod_eq_of_lt hr])
      split
      · rename_i hh
        rw [hs.mpr hh,Nat.choose_self,Nat.cast_one]
      · rename_i hh
        have hne := mt hs.mp hh
        have hlt := Nat.mod_lt (V x y + c) hq
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    simp only [he]
    exact (bin_add K h (bin_const K d c) (p^a-1)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  · have he (x : X) (y : Y) : V x y % p^a ≠ r :=
      ne_of_lt ((Nat.mod_lt _ hq).trans_le (le_of_not_gt hr))
    simp only [he,ite_false]
    change (0 : Matrix X Y K).rank ≤ _
    rw [Matrix.rank_zero]
    exact Nat.zero_le _

end Addition
end PHCC
