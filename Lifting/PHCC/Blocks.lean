module

public import Lifting.PHCC.Geometry
public import Lifting.PHCC.Growth
public import Lifting.PHCC.Synthesis

@[expose] public section

/-! The polynomial-size normal form for modular rectangle circuits. -/
namespace PHCC
open Filter

/-- The zero residue test on intersections of two n-bit inputs. -/
def ZPred (q n : ℕ) (x y : Bits n) : Bool := decide (bitOverlap x y % q = 0)

/-- The modulus may vary with n. Depth and the polynomial exponent are uniform. -/
def PolyZ (p : ℕ) (q : ℕ → ℕ) : Prop :=
  ∃ d C : ℕ, ∀ᶠ n in atTop, RC p ((n+2)^C) d (ZPred (q n) n)

/-- Central periodicity together with a polynomial-size intersection
counting circuit for the same prime power on the full input length. -/
def PolyNormal (F : ℕ → ℕ → Bool) (s p : ℕ) : Prop :=
  ∃ u a : ℕ → ℕ, PL u ∧ PL (fun n => p^(a n)) ∧
    (∀ᶠ n in atTop, Central (F n) n (u n) (s*p^(a n))) ∧ PolyZ p (fun n => p^(a n))

end PHCC

/-!
# Block reductions for modular intersection counts

Partition an arbitrary input among a bounded number of smaller blocks.
One gate checks a tuple of proposed residues and a disjunction accepts
the tuples with the requested total. Padding the unused coordinates with
ones lets a zero-residue circuit test any residue of a shorter input.
-/
namespace PHCC
open Finset

private theorem mod_sum_terms {ι : Type} (S : Finset ι) (f : ι → ℕ) (q : ℕ) :
    (∑ i ∈ S, f i) % q = (∑ i ∈ S, f i % q) % q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, Nat.add_mod, ih, Nat.add_mod_mod]

/-- Sum the residues supplied by a bounded number of circuits. -/
theorem residue_sum_fintype {ι A B : Type} [Fintype ι] {q p W d : ℕ}
    (f : ι → A → B → ℕ) (hq : 0 < q) (hk : Fintype.card ι ≤ W)
    (hw : q^(Fintype.card ι) ≤ W)
    (h : ∀ i r, RC p W d (fun x y => decide (f i x y % q = r % q))) (r : ℕ) :
    RC p W (d+4) (fun x y => decide ((∑ i, f i x y) % q = r % q)) := by
  classical
  let T := {t : ι → Fin q // (∑ i, (t i).val) % q = r % q}
  have hT : Fintype.card T ≤ W := by
    unfold T
    refine (Fintype.card_subtype_le _).trans ?_
    simpa only [Fintype.card_fun, Fintype.card_fin] using hw
  let g := fun (t : T) (x : A) (y : B) =>
    decide (∀ i, decide (f i x y % q = (t.val i).val % q) = true)
  have hg : ∀ t, RC p W (d+1) (g t) :=
    fun t => RC.conj hk (fun i x y => decide (f i x y % q = (t.val i).val % q))
      (fun i => h i (t.val i).val)
  have hc := Upper.anyOf hT g hg
  convert hc using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [g, decide_eq_true_eq]
  constructor
  · intro hxy
    have hs := mod_sum_terms univ (fun i => f i x y) q
    refine ⟨⟨fun i => ⟨_, Nat.mod_lt (f i x y) hq⟩, hs.symm.trans hxy⟩, ?_⟩
    exact fun i => (Nat.mod_mod (f i x y) q).symm
  · rintro ⟨t, ht⟩
    rw [mod_sum_terms univ (fun i => f i x y) q, ← t.property]
    have he : (∑ i, f i x y % q) = ∑ i, (t.val i).val :=
      sum_congr rfl fun i _ => (ht i).trans (Nat.mod_eq_of_lt (t.val i).isLt)
    rw [he]

theorem residue_sum {A B : Type} {K q p W d : ℕ} (f : Fin K → A → B → ℕ)
    (hq : 0 < q) (hk : K ≤ W) (hw : q^K ≤ W)
    (h : ∀ i r, RC p W d (fun x y => decide (f i x y % q = r % q))) (r : ℕ) :
    RC p W (d+4) (fun x y => decide ((∑ i, f i x y) % q = r % q)) :=
  residue_sum_fintype f hq (by simpa using hk) (by simpa using hw) h r

/-- Extend both strings by zero along an arbitrary embedding. -/
private theorem overlap_extend {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (x y : ι → Bool) :
    (∑ i, (x i && y i).toNat) =
    ∑ j, (Function.extend e x (fun _ => false) j &&
      Function.extend e y (fun _ => false) j).toNat := by
  apply Fintype.sum_of_injective e e.injective
  · intro j hj
    rw [Function.extend_apply' x _ j hj]
    rfl
  · intro i
    rw [e.injective.extend_apply, e.injective.extend_apply]

/-- Block reduction with arbitrary number, length and padding of blocks. -/
theorem expand_blocks {n m q p W d K : ℕ} (hq : 0 < q) (hn : n ≤ K*m)
    (hk : K ≤ W) (hw : q^K ≤ W)
    (h : ∀ r : ℕ, RC p W d (fun x y : Bits m => decide (bitOverlap x y % q = r % q)))
    (r : ℕ) :
    RC p W (d+4) (fun x y : Bits n => decide (bitOverlap x y % q = r % q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin K × Fin m) by simpa using hn)
  let block := fun (i : Fin K) (x : Bits n) (j : Fin m) =>
    Function.extend e x (fun _ => false) (i,j)
  let f := fun (i : Fin K) (x y : Bits n) => bitOverlap (block i x) (block i y)
  have hf : ∀ i s, RC p W d (fun x y => decide (f i x y % q = s % q)) :=
    fun i s => (h s).pull (block i) (block i)
  have hc := residue_sum f hq hk hw hf r
  convert hc using 1
  funext x y
  have he := overlap_extend e x y
  rw [Fintype.sum_prod_type] at he
  change bitOverlap x y = (∑ i, f i x y) at he
  rw [he]

private theorem offset {q : ℕ} (hq : 0 < q) (w r : ℕ) :
    (w + (q - r % q)) % q = 0 ↔ w % q = r % q := by
  have h : r % q + (q - r % q) = q := Nat.add_sub_of_le (Nat.mod_lt _ hq).le
  trans (w + (q - r % q) ≡ r % q + (q - r % q) [MOD q])
  · unfold Nat.ModEq
    rw [h, Nat.mod_self]
  · constructor
    · intro hw
      have he := Nat.ModEq.add_right_cancel' (q - r % q) hw
      simpa only [Nat.ModEq, Nat.mod_mod] using he
    · intro hw
      apply Nat.ModEq.add_right
      simpa only [Nat.ModEq, Nat.mod_mod] using hw

/-- Reserve q positions for the padding and keep the remaining pairs. -/
private theorem padded_residue {n m q p W d : ℕ} (hq : 0 < q) (hm : m+q ≤ n)
    (h : RC p W d (ZPred q n)) (r : ℕ) :
    RC p W d (fun x y : Bits m => decide (bitOverlap x y % q = r % q)) := by
  let b := q - r % q
  have hb : m+b ≤ n := by unfold b; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m ⊕ Fin b) ≤ Fintype.card (Fin n) by simpa using hb)
  let aug := fun x : Bits m => Sum.elim x (fun _ : Fin b => true)
  let pad := fun x : Bits m => Function.extend e (aug x) (fun _ => false)
  have he : ∀ x y, bitOverlap (pad x) (pad y) = bitOverlap x y + b := by
    intro x y
    have hh := overlap_extend e (aug x) (aug y)
    rw [Fintype.sum_sum_type] at hh
    unfold bitOverlap pad
    rw [← hh]
    simp [aug]
  have hc := h.pull pad pad
  convert hc using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [ZPred, he, decide_eq_true_eq]
  exact (offset hq _ r).symm

/-- Two blocks of size n-q suffice when q ≤ n/2. The construction
adds four layers, padded to the uniform bound d+5. -/
theorem z_residues {n q p W d : ℕ} (hq : 0 < q) (hqn : 2*q ≤ n)
    (hw : (n+2)^2 ≤ W) (h : RC p W d (ZPred q n)) (r : ℕ) :
    RC p W (d+5) (fun x y : Bits n => decide (bitOverlap x y % q = r % q)) := by
  have h2 : 2 ≤ W := (by nlinarith : 2 ≤ (n+2)^2).trans hw
  have hq' : q^2 ≤ W := (Nat.pow_le_pow_left (by omega : q ≤ n+2) 2).trans hw
  exact RC.pad (expand_blocks (m := n-q) hq (by omega) h2 hq'
    (padded_residue hq (by omega) h) r)

end PHCC
