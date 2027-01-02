module

public import Lifting.PHCC.Circuits
public import Mathlib.Data.Nat.Choose.Lucas

@[expose] public section

/-! Counting modulo a prime power by the base-p digits of the weight.
The digit identities and width estimate apply to both rectangle and query circuits. -/
namespace PHCC
open Finset

private lemma choose_digit {p : ℕ} (hp : p.Prime) (z i : ℕ) :
    z.choose (p ^ i) % p = z / p ^ i % p := by
  let : Fact p.Prime := ⟨hp⟩
  induction i generalizing z with
  | zero => simp
  | succ i ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := z) (p := p)
      (k := p ^ (i+1))
    unfold Nat.ModEq at h
    rw [h, Nat.pow_succ', Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_div_cancel_left _ hp.pos, ih, Nat.div_div_eq_div_mul]

private lemma modpow_iff_digits (p z k a : ℕ) :
    z % p ^ a = k % p ^ a ↔ ∀ i : Fin a, z / p ^ i.val % p = k / p ^ i.val % p := by
  induction a with
  | zero => simp [Nat.mod_one]
  | succ a ih =>
    rw [Fin.forall_fin_succ']
    change _ ↔ (∀ i : Fin a, z / p ^ i.val % p = k / p ^ i.val % p) ∧
      z / p ^ a % p = k / p ^ a % p
    rw [← ih]
    constructor
    · intro h
      rw [pow_succ] at h
      exact ⟨by simpa only [Nat.mod_mul_right_mod] using
          congrArg (fun x => x % p ^ a) h,
        by simpa only [Nat.mod_mul_right_div_self] using
          congrArg (fun x => x / p ^ a) h⟩
    · rintro ⟨h₁, h₂⟩
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := k), h₁, h₂]

private lemma bool_count {ι : Type} (s : Finset ι) (f : ι → Bool) :
    ∑ i ∈ s, (f i).toNat = (s.filter fun i => f i = true).card := by
  rw [card_filter]
  exact sum_congr rfl fun i _ => by cases f i <;> simp

/-- Counting the all-true subsets of cardinality t. -/
private lemma subset_count {n : ℕ} (t : ℕ) (f : Fin n → Bool) :
    (∑ S : ↥(powersetCard t (univ : Finset (Fin n))),
      (decide (∀ i : ↥S.val, f i.val = true)).toNat) =
    (∑ i, (f i).toNat).choose t := by
  rw [sum_coe_sort (powersetCard t (univ : Finset (Fin n))) (fun S => (decide (∀ i : ↥S, f i.val = true)).toNat),
    bool_count _ (fun S : Finset (Fin n) => decide (∀ i : ↥S, f i.val = true)), bool_count univ f,
    ← card_powersetCard]
  congr 1
  ext S
  simp [mem_powersetCard, Finset.subset_iff, and_comm]

private lemma offset_test {p : ℕ} (hp : p.Prime) (z t : ℕ) :
    (z + (p - t % p)) % p = 0 ↔ z % p = t % p := by
  have h : t % p + (p - t % p) = p := Nat.add_sub_of_le (Nat.mod_lt t hp.pos).le
  trans (z + (p - t % p) ≡ t % p + (p - t % p) [MOD p])
  · unfold Nat.ModEq
    rw [h, Nat.mod_self]
  · constructor
    · intro hz
      have := Nat.ModEq.add_right_cancel' (p - t % p) hz
      simpa only [Nat.ModEq, Nat.mod_mod] using this
    · intro hz
      apply Nat.ModEq.add_right
      simpa only [Nat.ModEq, Nat.mod_mod] using hz

variable {X Y : Type}

/-- A modular gate can test any residue by adding fewer than or equal to p ones. -/
private lemma rc_mod_test {p W d : ℕ} {ι : Type} [Fintype ι]
    (hp : p.Prime) (f : ι → X → Y → Bool) (hf : ∀ i, RC p W d (f i))
    (hw : Fintype.card ι + p ≤ W) (t : ℕ) :
    RC p W (d + 1) (fun x y => decide ((∑ i, (f i x y).toNat) % p = t % p)) := by
  let F : (ι ⊕ Fin (p - t % p)) → X → Y → Bool :=
    Sum.elim f (fun _ _ _ => true)
  have bound : Fintype.card (ι ⊕ Fin (p - t % p)) ≤ W := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hF : ∀ i, RC p W d (F i) := by
    rintro (i | _)
    · exact hf i
    · exact RC.rect d (fun _ => true) (fun _ => true)
  have gate := RC.modp bound hp.ne_zero F hF
  refine Eq.mp (congrArg (RC p W (d+1)) ?_) gate
  funext x y
  simp only [Fintype.sum_sum_type, F, Sum.elim_inl, Sum.elim_inr,
    Bool.toNat_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    offset_test hp]

/-- One layer of conjunctions enumerates the t-subsets. -/
private lemma rc_choose_test {n p W d t : ℕ} (hp : p.Prime)
    (f : Fin n → X → Y → Bool) (hf : ∀ i, RC p W d (f i))
    (hn : n ≤ W) (hw : n.choose t + p ≤ W) (k : ℕ) :
    RC p W (d + 2) (fun x y => decide ((∑ i, (f i x y).toNat).choose t % p = k % p)) := by
  let I := powersetCard t (univ : Finset (Fin n))
  let F : ↥I → X → Y → Bool :=
    fun S x y => decide (∀ i : ↥S.val, f i.val x y = true)
  have bound : Fintype.card ↥I + p ≤ W := by
    simpa only [I, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] using hw
  have hF : ∀ i, RC p W (d+1) (F i) := by
    intro S
    refine RC.conj ?_ (fun i : ↥S.val => f i.val) (fun i => hf i.val)
    simpa using (card_le_univ S.val).trans (by simpa using hn)
  have gate := rc_mod_test hp F hF bound k
  refine Eq.mp (congrArg (RC p W (d+2)) ?_) gate
  funext x y
  dsimp only [F, I]
  rw [subset_count t (fun i => f i x y)]

private lemma modpow_width {n p q t : ℕ} (ht : t ≤ q) :
    n.choose t + p ≤ (n + p + 2) ^ (q + 1) := by
  let B := n + p + 2
  have hB : 0 < B := by unfold B; omega
  have h₁ : n.choose t ≤ B ^ q := (Nat.choose_le_pow n t).trans
    ((Nat.pow_le_pow_left (show n ≤ B by unfold B; omega) t).trans
      (Nat.pow_le_pow_right hB ht))
  have h₂ : p ≤ B ^ q * p := Nat.le_mul_of_pos_left p (pow_pos hB q)
  calc
    _ ≤ B ^ q + B ^ q * p := Nat.add_le_add h₁ h₂
    _ = B ^ q * (1 + p) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ B ^ q * B := Nat.mul_le_mul_left _ (by unfold B; omega)
    _ = _ := (pow_succ B q).symm

/-- The base-p digit tests take three layers, also for the trivial modulus p^0. -/
theorem rc_modpow {n p d a W : ℕ} (hp : Nat.Prime p)
    (f : Fin n → X → Y → Bool) (hf : ∀ i, RC p W d (f i))
    (hw : (n+p+2)^(p^a+1) ≤ W) (k : ℕ) :
    RC p W (d+3) (fun x y => decide ((∑ i, (f i x y).toNat) % p^a = k % p^a)) := by
  have hn : n ≤ W := (show n ≤ n+p+2 by omega).trans
    ((Nat.le_self_pow (Nat.succ_ne_zero (p^a)) _).trans hw)
  have ha : Fintype.card (Fin a) ≤ W := by
    rw [Fintype.card_fin]
    have hap : a ≤ p ^ a := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le a)
    exact hap.trans (((Nat.lt_two_pow_self (n := p ^ a)).le).trans
      (((Nat.pow_le_pow_left (show 2 ≤ n+p+2 by omega) (p ^ a)).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))).trans hw))
  let F : Fin a → X → Y → Bool := fun i x y =>
    decide ((∑ j, (f j x y).toNat).choose (p ^ i.val) % p = k / p ^ i.val % p)
  have hF : ∀ i, RC p W (d+2) (F i) := by
    intro i
    exact rc_choose_test hp f hf hn
      ((modpow_width (Nat.pow_le_pow_right hp.pos i.isLt.le)).trans hw)
      (k / p ^ i.val)
  have gate := RC.conj ha F hF
  refine Eq.mp (congrArg (RC p W (d+3)) ?_) gate
  funext x y
  simp only [F, decide_eq_true_eq, choose_digit hp, modpow_iff_digits p _ _ a]

end PHCC

/-! Prime-power residue tests in ordinary circuits on query bits. -/
namespace PHCC
open Finset

variable {N : ℕ}

/-- A modular gate can test any residue by adding fewer than or equal to p ones. -/
private lemma qc_mod_test {p W d : ℕ} {ι : Type} [Fintype ι]
    (hp : p.Prime) (f : ι → (Fin N → Bool) → Bool) (hf : ∀ i, QC p W d (f i))
    (hw : Fintype.card ι + p ≤ W) (t : ℕ) :
    QC p W (d + 1) (fun x => decide ((∑ i, (f i x).toNat) % p = t % p)) := by
  let F : (ι ⊕ Fin (p - t % p)) → (Fin N → Bool) → Bool :=
    Sum.elim f (fun _ _ => true)
  have bound : Fintype.card (ι ⊕ Fin (p - t % p)) ≤ W := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hF : ∀ i, QC p W d (F i) := by
    rintro (i | _)
    · exact hf i
    · exact QC.const d true
  have gate := QC.modp bound hp.ne_zero F hF
  refine Eq.mp (congrArg (QC p W (d+1)) ?_) gate
  funext x
  simp only [Fintype.sum_sum_type, F, Sum.elim_inl, Sum.elim_inr,
    Bool.toNat_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    offset_test hp]

/-- One layer of conjunctions enumerates the t-subsets. -/
private lemma qc_choose_test {n p W d t : ℕ} (hp : p.Prime)
    (f : Fin n → (Fin N → Bool) → Bool) (hf : ∀ i, QC p W d (f i))
    (hn : n ≤ W) (hw : n.choose t + p ≤ W) (k : ℕ) :
    QC p W (d + 2) (fun x => decide ((∑ i, (f i x).toNat).choose t % p = k % p)) := by
  let I := powersetCard t (univ : Finset (Fin n))
  let F : ↥I → (Fin N → Bool) → Bool :=
    fun S x => decide (∀ i : ↥S.val, f i.val x = true)
  have bound : Fintype.card ↥I + p ≤ W := by
    simpa only [I, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin] using hw
  have hF : ∀ i, QC p W (d+1) (F i) := by
    intro S
    refine QC.conj ?_ (fun i : ↥S.val => f i.val) (fun i => hf i.val)
    simpa using (card_le_univ S.val).trans (by simpa using hn)
  have gate := qc_mod_test hp F hF bound k
  refine Eq.mp (congrArg (QC p W (d+2)) ?_) gate
  funext x
  dsimp only [F, I]
  rw [subset_count t (fun i => f i x)]

/-- The base-p digit tests take three layers, also for the trivial modulus p^0. -/
theorem qc_modpow {N n p d a W : ℕ} (hp : Nat.Prime p)
    (f : Fin n → (Fin N → Bool) → Bool) (hf : ∀ i, QC p W d (f i))
    (hw : (n+p+2)^(p^a+1) ≤ W) (k : ℕ) :
    QC p W (d+3) (fun x => decide ((∑ i, (f i x).toNat) % p^a = k % p^a)) := by
  have hn : n ≤ W := (show n ≤ n+p+2 by omega).trans
    ((Nat.le_self_pow (Nat.succ_ne_zero (p^a)) _).trans hw)
  have ha : Fintype.card (Fin a) ≤ W := by
    rw [Fintype.card_fin]
    have hap : a ≤ p ^ a := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le a)
    exact hap.trans (((Nat.lt_two_pow_self (n := p ^ a)).le).trans
      (((Nat.pow_le_pow_left (show 2 ≤ n+p+2 by omega) (p ^ a)).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))).trans hw))
  let F : Fin a → (Fin N → Bool) → Bool := fun i x =>
    decide ((∑ j, (f j x).toNat).choose (p ^ i.val) % p = k / p ^ i.val % p)
  have hF : ∀ i, QC p W (d+2) (F i) := by
    intro i
    exact qc_choose_test hp f hf hn
      ((modpow_width (Nat.pow_le_pow_right hp.pos i.isLt.le)).trans hw)
      (k / p ^ i.val)
  have gate := QC.conj ha F hF
  refine Eq.mp (congrArg (QC p W (d+3)) ?_) gate
  funext x
  simp only [F, decide_eq_true_eq, choose_digit hp, modpow_iff_digits p _ _ a]

end PHCC
