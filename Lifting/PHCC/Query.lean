module

public import Lifting.PHCC.Lower
public import Lifting.PHCC.Polynomial

@[expose] public section

/-!
# Counting a polylogarithmic number of flags with ordinary circuits

A node guesses a tuple of lower bounds on the child counts whose sum reaches
the threshold. Each guess requires a single AND of child thresholds. A tree
of branching factor b = ⌊√(log₂ n)⌋ has enough leaves at constant height,
and the number of guesses at each node is eventually at most n.
-/
namespace PHCC

open Filter Finset

namespace QuerySmall

variable {n d W b m : ℕ}

/-- Combine b children, each counting m bits, by a disjunction of conjunctions. -/
private theorem node (hb : b ≤ W) (hw : (m+1)^b ≤ W)
    (f : Fin b → Fin m → (Fin n → Bool) → Bool)
    (hf : ∀ i t, QC 0 W d (fun x => decide (t ≤ ∑ j, (f i j x).toNat)))
    (t : ℕ) :
    QC 0 W (d+4) (fun x => decide (t ≤ ∑ i, ∑ j, (f i j x).toNat)) := by
  let count (i : Fin b) (x : Fin n → Bool) := ∑ j, (f i j x).toNat
  let P (a : Fin b → Fin (m+1)) := t ≤ ∑ i, (a i).val
  let _ : DecidablePred P := fun a => Nat.decLe _ _
  have hP : Fintype.card {a // P a} ≤ W := by
    refine (Fintype.card_subtype_le P).trans ?_
    simpa only [Fintype.card_fun, Fintype.card_fin] using hw
  let G (a : {a // P a}) (x : Fin n → Bool) :=
    decide (∀ i, decide ((a.val i).val ≤ count i x) = true)
  have hG : ∀ a, QC 0 W (d+1) (G a) := by
    intro a
    have hc := QC.conj (by simpa using hb : Fintype.card (Fin b) ≤ W)
      (fun i x => decide ((a.val i).val ≤ count i x)) (fun i => hf i _)
    convert hc using 1
    funext x
    simp [G]
  have h := QC.anyOf hP G hG
  convert h using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [G, decide_eq_true_eq]
  constructor
  · intro ht
    have hbound (i : Fin b) : count i x < m+1 := by
      apply Nat.lt_succ_of_le
      unfold count
      refine (sum_le_sum fun j _ => Bool.toNat_le (f i j x)).trans ?_
      simp
    exact ⟨⟨fun i => ⟨count i x, hbound i⟩, ht⟩, fun _ => le_rfl⟩
  · rintro ⟨a, ha⟩
    exact le_trans (show t ≤ ∑ i, (a.val i).val from a.property)
      (sum_le_sum fun i _ => ha i)

/-- A full b-ary tree of height k needs four additional layers per level. -/
private theorem tree (k : ℕ) (hb : 0 < b) (hbW : b ≤ W) (hw : (b^k+1)^b ≤ W)
    (f : Fin (b^k) → (Fin n → Bool) → Bool) (hf : ∀ i, QC 0 W d (f i)) (t : ℕ) :
    QC 0 W (d+4*k) (fun x => decide (t ≤ ∑ i, (f i x).toNat)) := by
  induction k generalizing t with
  | zero =>
    revert f
    rw [Nat.pow_zero, Nat.mul_zero, Nat.add_zero]
    intro f hf
    simp only [Fin.sum_univ_one]
    match t with
    | 0 => simpa using (QC.const (n := n) (p := 0) (W := W) d true)
    | 1 =>
      convert hf 0 using 1
      funext x
      cases f 0 x <;> rfl
    | u+2 =>
      convert (QC.const (n := n) (p := 0) (W := W) d false) using 1
      funext x
      have h : ¬u + 2 ≤ (f 0 x).toNat := by
        have := Bool.toNat_le (f 0 x)
        omega
      simp [h]
  | succ k ih =>
    let e : (Fin b × Fin (b^k)) ≃ Fin (b^(k+1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ'])
    have hsmall : (b^k+1)^b ≤ W :=
      (Nat.pow_le_pow_left (Nat.add_le_add_right
        (Nat.pow_le_pow_right hb (Nat.le_succ k)) 1) b).trans hw
    have h := node hbW hsmall (fun i j => f (e (i,j)))
      (fun i => ih hsmall _ (fun j => hf (e (i,j)))) t
    rw [Nat.mul_succ, ← Nat.add_assoc]
    convert h using 1
    funext x
    have he := e.sum_comp (fun i => (f i x).toNat)
    rw [Fintype.sum_prod_type] at he
    simp only [he]

/-- Unused leaves compute the constant zero. -/
private theorem padded (k : ℕ) (hb : 0 < b) (hbW : b ≤ W) (hw : (b^k+1)^b ≤ W)
    (hm : m ≤ b^k) (f : Fin m → (Fin n → Bool) → Bool)
    (hf : ∀ i, QC 0 W d (f i)) (t : ℕ) :
    QC 0 W (d+4*k) (fun x => decide (t ≤ ∑ i, (f i x).toNat)) := by
  let g (i : Fin (b^k)) : (Fin n → Bool) → Bool :=
    if h : i.val < m then f ⟨i.val, h⟩ else fun _ => false
  have hg (i : Fin (b^k)) : QC 0 W d (g i) := by
    unfold g
    split
    · exact hf _
    · exact QC.const d false
  have h := tree k hb hbW hw g hg t
  convert h using 1
  funext x
  have he : ∑ i, (f i x).toNat = ∑ i, (g i x).toNat := by
    refine Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm) _ _ ?_ ?_
    · intro i hi
      have hi' : ¬ i.val < m := fun hlt => hi ⟨⟨i.val, hlt⟩, rfl⟩
      simp [g, hi']
    · intro i
      simp [g]
  simp only [he]

end QuerySmall

/-- At any fixed polynomial in log(n) many inputs, every threshold can
be computed using fixed additional depth and fan-in at most n+2. -/
theorem query_small_count (m : ℕ → ℕ) (hm : PL m) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ {d W : ℕ}, n+2 ≤ W →
      ∀ (f : Fin (m n) → (Fin n → Bool) → Bool), (∀ i, QC 0 W d (f i)) →
      ∀ t : ℕ, QC 0 W (d+D) (fun x => decide (t ≤ ∑ i, (f i x).toNat)) := by
  obtain ⟨k, hk⟩ := hm
  refine ⟨4*(4*k), ?_⟩
  filter_upwards [hk, SmallCount.branching k] with n hn htree
  obtain ⟨b, hb, hbn, hcap, hw⟩ := htree
  intro d W hW f hf t
  exact QuerySmall.padded (4*k) hb (by omega) (by omega) (hn.trans hcap) f hf t

end PHCC

/-!
# Polynomial-size ordinary circuits for eventually constant central intervals

For each of the two tails use input literals as flags. A bucket's flag is
the OR over literals hashing to that bucket. The same perfect hash family
and the same counting argument work for positive and negative literals.
-/

namespace PHCC

open Finset Filter

namespace QueryPoly

variable {n m W D u : ℕ}

private def bucket (f : Fin n → (Fin n → Bool) → Bool) (h : Fin n → Fin m)
    (b : Fin m) (x : Fin n → Bool) : Bool :=
  decide (b ∈ (univ.filter fun j => f j x = true).image h)

private theorem bucket_count (f : Fin n → (Fin n → Bool) → Bool)
    (h : Fin n → Fin m) (x : Fin n → Bool) :
    (∑ b, (bucket f h b x).toNat) = #((univ.filter fun j => f j x = true).image h) := by
  rw [QC.weight_card (fun b => bucket f h b x)]
  simp only [bucket, decide_eq_true_eq, filter_mem_eq_inter, univ_inter]

private theorem bucket_qc (f : Fin n → (Fin n → Bool) → Bool)
    (hf : ∀ j, QC 0 W 1 (f j)) (hn : n ≤ W) (h : Fin n → Fin m) (b : Fin m) :
    QC 0 W 4 (bucket f h b) := by
  have hc := QC.anyOf (by simpa using hn : Fintype.card (Fin n) ≤ W)
    (fun j x => if h j = b then f j x else false) (p := 0) (d := 1) (by
      intro j
      by_cases he : h j = b
      · simpa [he] using hf j
      · simpa [he] using QC.const (n := n) (p := 0) (W := W) 1 false)
  convert hc using 1
  funext x
  simp [bucket, and_comm]

private theorem threshold (f : Fin n → (Fin n → Bool) → Bool)
    (hf : ∀ j, QC 0 W 1 (f j)) (hn : n+1 ≤ W)
    (h : Fin (n+1) → Fin n → Fin m)
    (hh : ∀ U : Finset (Fin n), U.card ≤ u → ∃ i, Set.InjOn (h i) (↑U : Set (Fin n)))
    (count : ∀ (a : Fin m → (Fin n → Bool) → Bool),
      (∀ i, QC 0 W 4 (a i)) → ∀ t : ℕ, QC 0 W (4+D)
        (fun x => decide (t ≤ ∑ i, (a i x).toNat)))
    (t : ℕ) (ht : t ≤ u) :
    QC 0 W (4+D+3) (fun x => decide (t ≤ ∑ i, (f i x).toNat)) := by
  have hc := QC.anyOf (by simpa using hn : Fintype.card (Fin (n+1)) ≤ W)
    (fun i (x : Fin n → Bool) => decide (t ≤ ∑ b, (bucket f (h i) b x).toNat))
    (fun i => count (bucket f (h i)) (bucket_qc f hf (by omega) (h i)) t)
  convert hc using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, bucket_count, QC.weight_card (fun i => f i x)]
  exact Polynomial.threshold_image h hh _ ht

end QueryPoly

/-- A constant central interval with polylogarithmic tails gives
polynomial-size, fixed-depth ordinary circuits with linear fan-in. -/
theorem query_poly_upper_linear (F : ℕ → ℕ → Bool) (u : ℕ → ℕ) (hu : PL u)
    (hc : ∀ᶠ n in atTop, Central (F n) n (u n) 1) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ W, 2*n+2 ≤ W → QC 0 W D (queryLift (F n) n) := by
  have hm : PL (fun n => 2 * (u n)^2 + 2) :=
    ((PL.const 2).mul (hu.pow 2)).add (PL.const 2)
  obtain ⟨D, hD⟩ := query_small_count _ hm
  refine ⟨4+D+3+8, ?_⟩
  filter_upwards [hc, hD, hu.small] with n hcen hcount hsmall
  intro W hW
  obtain ⟨h, hh⟩ := perfect_hash n (u n)
  have hn : n+1 ≤ W := by omega
  have count := hcount (d := 4) (W := W) (by omega)
  refine qc_upper_tests (F n) hcen (by omega)
    (QueryPoly.threshold (fun i x => x i) (QC.input 1) hn h hh count) ?_
  intro k hk
  have ht := QueryPoly.threshold (fun i x => !(x i))
    (fun i => QC.neg (QC.input 0 i)) hn h hh count k hk
  simp_rw [QC.weight_neg] at ht
  exact ht

theorem query_poly_upper (F : ℕ → ℕ → Bool) (u : ℕ → ℕ) (hu : PL u)
    (hc : ∀ᶠ n in atTop, Central (F n) n (u n) 1) :
    ∃ D C : ℕ, ∀ᶠ n in atTop, QC 0 ((n+2)^C) D (queryLift (F n) n) := by
  obtain ⟨D, hD⟩ := query_poly_upper_linear F u hu hc
  refine ⟨D, 2, ?_⟩
  filter_upwards [hD] with n hn
  exact hn _ (by nlinarith)

end PHCC

/-!
# Classifications for ordinary symmetric circuits

Substituting AND for each input coordinate preserves depth and fan-in.
This lets the rectangle lower bounds apply to ordinary circuits. In the
other direction, the constructions use only literals and constants as
leaves. The geometric hypotheses are needed only for necessity.
-/

namespace PHCC
open Filter

/-- Fixed-depth ordinary circuits of quasipolynomial fan-in. -/
def QQuery (p : ℕ) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧ ∀ᶠ n in atTop, QC p (2^(b n)) d (queryLift (F n) n)

/-- Fixed-depth ordinary circuits of polynomial fan-in. -/
def PolyQuery (p : ℕ) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ d C : ℕ, ∀ᶠ n in atTop, QC p ((n+2)^C) d (queryLift (F n) n)

variable {F : ℕ → ℕ → Bool} {p : ℕ}

theorem QQuery.lift_and (h : QQuery p F) : QRect p Bool.and F := by
  obtain ⟨d, b, hb, hc⟩ := h
  exact ⟨d, b, hb, hc.mono fun n hn => qc_to_rc (F n) hn⟩

theorem PolyQuery.lift_and (h : PolyQuery p F) : PolyRect p Bool.and F := by
  obtain ⟨d, C, hc⟩ := h
  exact ⟨d, C, hc.mono fun n hn => qc_to_rc (F n) hn⟩

theorem PolyQuery.to_quasi (h : PolyQuery p F) : QQuery p F := by
  obtain ⟨d, C, hc⟩ := h
  obtain ⟨b, hb, hw⟩ := (PL.const C).exponential 0
  refine ⟨d, b, hb, ?_⟩
  filter_upwards [hc, hw] with n hd hn
  exact hd.widen hn

theorem query_mod_sufficient (hp : p.Prime) (h : PrimePeriod F 1 p) :
    QQuery p F := by
  obtain ⟨u, a, hu, ha, hc⟩ := h
  obtain ⟨b, hb, hw⟩ := ((hu.add ha).add (PL.const 2)).exponential p
  refine ⟨24, b, hb, ?_⟩
  filter_upwards [hc, hw] with n hn hn'
  rw [Nat.one_mul] at hn
  exact (qc_upper (F n) (.inr ⟨hp, a n, rfl⟩) hn).widen hn'

theorem query_poly_sufficient (h : ShortPeriod F 1) : PolyQuery 0 F := by
  obtain ⟨u, hu, hc⟩ := h
  exact query_poly_upper F u hu hc

/-- Prime-modular quasipolynomial-size classification. -/
theorem query_mod_iff (hp : p.Prime) (geo : Geometry p) :
    QQuery p F ↔ PrimePeriod F 1 p :=
  ⟨fun h => mod_necessary and_dep (.inl rfl) and_type hp geo h.lift_and,
    query_mod_sufficient hp⟩

/-- Ordinary quasipolynomial-size classification. -/
theorem query_ph_iff (geo2 : Geometry 2) (geo3 : Geometry 3) :
    QQuery 0 F ↔ ShortPeriod F 1 :=
  ⟨fun h => ph_necessary and_dep (.inl rfl) and_type geo2 geo3 h.lift_and,
    fun h => (query_poly_sufficient h).to_quasi⟩

/-- Ordinary polynomial-size classification. -/
theorem query_poly_iff (geo2 : Geometry 2) (geo3 : Geometry 3) :
    PolyQuery 0 F ↔ ShortPeriod F 1 :=
  ⟨fun h => (query_ph_iff geo2 geo3).mp h.to_quasi, query_poly_sufficient⟩

/-- The prime-modular AND lift preserves quasipolynomial computability
in both directions. -/
theorem query_mod_lifting (hp : p.Prime) (geo : Geometry p) :
    QQuery p F ↔ QRect p Bool.and F :=
  ⟨QQuery.lift_and, fun h => query_mod_sufficient hp
    (mod_necessary and_dep (.inl rfl) and_type hp geo h)⟩

/-- For the non-modular AND lift the ordinary circuit can have polynomial
fan-in even when the rectangle circuit has quasipolynomial fan-in. -/
theorem query_ph_lifting (geo2 : Geometry 2) (geo3 : Geometry 3) :
    PolyQuery 0 F ↔ QRect 0 Bool.and F :=
  ⟨fun h => h.to_quasi.lift_and, fun h => query_poly_sufficient
    (ph_necessary and_dep (.inl rfl) and_type geo2 geo3 h)⟩

end PHCC
