module

public import Lifting.PHCC.Growth
public import Lifting.PHCC.Synthesis
public import Mathlib.Algebra.BigOperators.Fin

/-! Perfect hashing and polynomial-width rectangle circuits. -/

@[expose] public section

namespace PHCC

open Finset

open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A map having a collision at distinct x and y has one free value fewer.
Overwrite the value at y to encode an arbitrary color together with that map. -/
private theorem collision_count (Y : Type*) [Fintype Y] [DecidableEq Y] (x y : X) :
    Fintype.card Y * #{f : X → Y | x ≠ y ∧ f x = f y} ≤ Fintype.card (X → Y) := by
  let g : Y × {f : X → Y // x ≠ y ∧ f x = f y} → (X → Y) :=
    fun p => Function.update p.2.val y p.1
  have hg : Function.Injective g := by
    rintro ⟨a,⟨f,hxy,hf⟩⟩ ⟨b,⟨r,_,hr⟩⟩ h
    change Function.update f y a = Function.update r y b at h
    have heq (z : X) (hz : z ≠ y) : f z = r z := by
      simpa only [Function.update_of_ne hz] using congrFun h z
    apply Prod.ext
    · simpa using congrFun h y
    · apply Subtype.ext
      change f = r
      funext z
      by_cases hz : z = y
      · rw [hz, ← hf, ← hr, heq x hxy]
      · exact heq z hz
  simpa only [Fintype.card_prod, Fintype.card_subtype] using Fintype.card_le_of_injective g hg

/-- A union bound over ordered pairs in U shows at least half the maps
are injective there, provided the palette contains at least 2 |U|² colors. -/
private theorem many_injective (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (U : Finset X) (hu : 2 * U.card^2 ≤ Fintype.card Y) :
    2 * #{f : X → Y | ¬ Set.InjOn f ↑U} ≤ Fintype.card (X → Y) := by
  let C (p : X × X) := univ.filter fun f : X → Y => p.1 ≠ p.2 ∧ f p.1 = f p.2
  have hs : (univ.filter fun f : X → Y => ¬ Set.InjOn f ↑U) ⊆ (U ×ˢ U).biUnion C := by
    intro f hf
    have h := (mem_filter.mp hf).2
    by_contra hn
    apply h
    intro x hx y hy heq
    by_contra hxy
    exact hn (mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
      mem_filter.mpr ⟨mem_univ _, hxy, heq⟩⟩)
  have hb : Fintype.card Y * #{f : X → Y | ¬ Set.InjOn f ↑U}
      ≤ U.card^2 * Fintype.card (X → Y) := by
    refine (Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
    rw [mul_sum]
    have h := sum_le_card_nsmul (U ×ˢ U) (fun p => Fintype.card Y * (C p).card)
      (Fintype.card (X → Y)) (fun p _ => collision_count Y p.1 p.2)
    simpa only [card_product, smul_eq_mul, sq] using h
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Y))
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left 2 hb).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hu

/-- A single map separates at least half of any given family of small sets. -/
private theorem halve_unseparated (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (A : Finset (Finset X)) (ha : ∀ U ∈ A, 2 * U.card^2 ≤ Fintype.card Y) :
    ∃ f : X → Y, 2 * #{U ∈ A | ¬ Set.InjOn f ↑(U : Finset X)} ≤ A.card := by
  have h : (∑ f : X → Y, 2 * #{U ∈ A | ¬ Set.InjOn f ↑(U : Finset X)})
      ≤ ∑ _f : X → Y, A.card := by
    simp only [card_filter]
    rw [← mul_sum, sum_comm, mul_sum]
    have hh := sum_le_card_nsmul A
      (fun U => 2 * #{f : X → Y | ¬ Set.InjOn f ↑(U : Finset X)}) (Fintype.card (X → Y))
      (fun U hU => many_injective Y U (ha U hU))
    simpa only [card_filter, sum_const, card_univ, smul_eq_mul, mul_comm] using hh
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨f,hf⟩

/-- Greedily halve the family of sets still needing an injective map. -/
private theorem separate_sets (Y : Type*) [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (k : ℕ) (A : Finset (Finset X)) (ha : ∀ U ∈ A, 2 * U.card^2 ≤ Fintype.card Y)
    (hk : A.card < 2^k) :
    ∃ h : Fin k → X → Y, ∀ U ∈ A, ∃ i, Set.InjOn (h i) ↑(U : Finset X) := by
  induction k generalizing A with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    intro U hU
    have := card_pos.mpr ⟨U,hU⟩
    rw [pow_zero] at hk
    omega
  | succ k ih =>
    obtain ⟨f,hf⟩ := halve_unseparated Y A ha
    let B := A.filter fun U => ¬ Set.InjOn f ↑(U : Finset X)
    have hB : B.card < 2^k := by
      rw [Nat.pow_succ'] at hk
      exact Nat.lt_of_mul_lt_mul_left (hf.trans_lt hk)
    obtain ⟨g,hg⟩ := ih B (fun U hU => ha U (mem_filter.mp hU).1) hB
    refine ⟨Fin.cons f g, ?_⟩
    intro U hU
    by_cases hu : Set.InjOn f ↑(U : Finset X)
    · exact ⟨0,by simpa using hu⟩
    · obtain ⟨i,hi⟩ := hg U (mem_filter.mpr ⟨hU,hu⟩)
      exact ⟨i.succ,by simpa using hi⟩

/-- A nonuniform perfect hash family of n+1 maps, each using 2t²+2 colors.
The same family works simultaneously for every set of at most t positions. -/
theorem perfect_hash (n t : ℕ) :
    ∃ h : Fin (n+1) → Fin n → Fin (2*t^2+2),
      ∀ U : Finset (Fin n), U.card ≤ t → ∃ i, Set.InjOn (h i) (↑U : Set (Fin n)) := by
  let A := univ.filter fun U : Finset (Fin n) => U.card ≤ t
  have ha : ∀ U ∈ A, 2 * U.card^2 ≤ Fintype.card (Fin (2*t^2+2)) := by
    intro U hU
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (mem_filter.mp hU).2 2)).trans
      (Nat.le_add_right _ _)
  have hk : A.card < 2^(n+1) := by
    refine (card_filter_le _ _).trans_lt ?_
    rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  obtain ⟨h,hh⟩ := separate_sets (Fin (2*t^2+2)) (n+1) A ha hk
  exact ⟨h, fun U hU => hh U (mem_filter.mpr ⟨mem_univ _,hU⟩)⟩

end PHCC

/-!
# Counting a polylogarithmic number of flags in fixed depth

A node guesses a tuple of lower bounds on the child counts whose sum reaches
the threshold. Each guess requires a single AND of child thresholds. A tree
of branching factor b = ⌊√(log₂ n)⌋ has enough leaves at constant height,
and the number of guesses at each node is eventually at most n.
-/
namespace PHCC

open Filter Finset

namespace SmallCount

variable {X Y : Type} {d W b m : ℕ}

private theorem anyOf {ι : Type} [Fintype ι] (hw : Fintype.card ι ≤ W)
    (f : ι → X → Y → Bool) (hf : ∀ i, RC 0 W d (f i)) :
    RC 0 W (d+3) (fun x y => decide (∃ i, f i x y = true)) := by
  have h := RC.neg (RC.conj hw (fun i x y => !(f i x y)) (fun i => RC.neg (hf i)))
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp

/-- Combine b children, each counting m bits, by a disjunction of conjunctions. -/
private theorem node (hb : b ≤ W) (hw : (m+1)^b ≤ W)
    (f : Fin b → Fin m → X → Y → Bool)
    (hf : ∀ i t, RC 0 W d (fun x y => decide (t ≤ ∑ j, (f i j x y).toNat)))
    (t : ℕ) :
    RC 0 W (d+4) (fun x y => decide (t ≤ ∑ i, ∑ j, (f i j x y).toNat)) := by
  let count (i : Fin b) (x : X) (y : Y) := ∑ j, (f i j x y).toNat
  let P (a : Fin b → Fin (m+1)) := t ≤ ∑ i, (a i).val
  let _ : DecidablePred P := fun a => Nat.decLe _ _
  have hP : Fintype.card {a // P a} ≤ W := by
    refine (Fintype.card_subtype_le P).trans ?_
    simpa only [Fintype.card_fun, Fintype.card_fin] using hw
  let G (a : {a // P a}) (x : X) (y : Y) :=
    decide (∀ i, decide ((a.val i).val ≤ count i x y) = true)
  have hG : ∀ a, RC 0 W (d+1) (G a) := by
    intro a
    have hc := RC.conj (by simpa using hb : Fintype.card (Fin b) ≤ W)
      (fun i x y => decide ((a.val i).val ≤ count i x y)) (fun i => hf i _)
    convert hc using 1
    funext x y
    simp [G]
  have h := anyOf hP G hG
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [G, decide_eq_true_eq]
  constructor
  · intro ht
    have hbound (i : Fin b) : count i x y < m+1 := by
      apply Nat.lt_succ_of_le
      unfold count
      refine (sum_le_sum fun j _ => Bool.toNat_le (f i j x y)).trans ?_
      simp
    exact ⟨⟨fun i => ⟨count i x y, hbound i⟩, ht⟩, fun _ => le_rfl⟩
  · rintro ⟨a, ha⟩
    exact le_trans (show t ≤ ∑ i, (a.val i).val from a.property)
      (sum_le_sum fun i _ => ha i)

/-- A full b-ary tree of height k needs four additional layers per level. -/
private theorem tree (k : ℕ) (hb : 0 < b) (hbW : b ≤ W) (hw : (b^k+1)^b ≤ W)
    (f : Fin (b^k) → X → Y → Bool) (hf : ∀ i, RC 0 W d (f i)) (t : ℕ) :
    RC 0 W (d+4*k) (fun x y => decide (t ≤ ∑ i, (f i x y).toNat)) := by
  induction k generalizing t with
  | zero =>
    revert f
    rw [Nat.pow_zero, Nat.mul_zero, Nat.add_zero]
    intro f hf
    simp only [Fin.sum_univ_one]
    match t with
    | 0 => simpa using (RC.rect (p := 0) (W := W) d (fun _ : X => true) (fun _ : Y => true))
    | 1 =>
      convert hf 0 using 1
      funext x y
      cases f 0 x y <;> rfl
    | u+2 =>
      convert (RC.rect (p := 0) (W := W) d (fun _ : X => false) (fun _ : Y => true)) using 1
      funext x y
      have h : ¬u + 2 ≤ (f 0 x y).toNat := by
        have := Bool.toNat_le (f 0 x y)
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
    funext x y
    have he := e.sum_comp (fun i => (f i x y).toNat)
    rw [Fintype.sum_prod_type] at he
    simp only [he]

/-- Unused leaves compute the constant zero. -/
private theorem padded (k : ℕ) (hb : 0 < b) (hbW : b ≤ W) (hw : (b^k+1)^b ≤ W)
    (hm : m ≤ b^k) (f : Fin m → X → Y → Bool)
    (hf : ∀ i, RC 0 W d (f i)) (t : ℕ) :
    RC 0 W (d+4*k) (fun x y => decide (t ≤ ∑ i, (f i x y).toNat)) := by
  let g (i : Fin (b^k)) : X → Y → Bool :=
    if h : i.val < m then f ⟨i.val, h⟩ else fun _ _ => false
  have hg (i : Fin (b^k)) : RC 0 W d (g i) := by
    unfold g
    split
    · exact hf _
    · exact RC.rect d (fun _ => false) (fun _ => true)
  have h := tree k hb hbW hw g hg t
  convert h using 1
  funext x y
  have he : ∑ i, (f i x y).toNat = ∑ i, (g i x y).toNat := by
    refine Fintype.sum_of_injective (Fin.castLE hm) (Fin.castLE_injective hm) _ _ ?_ ?_
    · intro i hi
      have hi' : ¬ i.val < m := fun hlt => hi ⟨⟨i.val, hlt⟩, rfl⟩
      simp [g, hi']
    · intro i
      simp [g]
  simp only [he]

/-- At height 4k the tree covers (log₂(n)+2)^k leaves. The enumeration
of all candidate child counts uses at most (2^b)^b ≤ n terms. -/
theorem branching (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, 0 < b ∧ b ≤ n ∧
      (Nat.log 2 n + 2)^k ≤ b^(4*k) ∧ (b^(4*k)+1)^b ≤ n := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (4*k) (by norm_num : (1:ℝ) < 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop (2^((N+2)*(N+2)) : ℕ)] with n hn
  let b := Nat.sqrt (Nat.log 2 n)
  have hb : N + 2 ≤ b := Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by decide) hn)
  have hpos : n ≠ 0 := by
    have : 0 < (2:ℕ)^((N+2)*(N+2)) := by positivity
    omega
  refine ⟨b, by omega, (Nat.sqrt_le_self _).trans (Nat.log_le_self _ _), ?_, ?_⟩
  · have hlog : Nat.log 2 n < (b+1)^2 := Nat.lt_succ_sqrt' _
    have hbb : b+2 ≤ b^2 := by nlinarith
    have hcap : Nat.log 2 n + 2 ≤ b^4 := by
      calc
        _ ≤ (b+2)^2 := by nlinarith
        _ ≤ (b^2)^2 := Nat.pow_le_pow_left hbb _
        _ = _ := by ring
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hcap k
  · have hs : (b:ℝ)^(4*k) < (2:ℝ)^b := by
      have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^b)).mp (hN b (by omega))
      simpa using ht
    have ht : b^(4*k) < (2:ℕ)^b := by exact_mod_cast hs
    calc
      _ ≤ (2^b)^b := Nat.pow_le_pow_left ht _
      _ = (2:ℕ)^(b*b) := (Nat.pow_mul _ _ _).symm
      _ ≤ (2:ℕ)^(Nat.log 2 n) := Nat.pow_le_pow_right (by decide) (Nat.sqrt_le _)
      _ ≤ n := Nat.pow_log_le_self 2 hpos

end SmallCount

/-- At any fixed polynomial in log(n) many inputs, every threshold can
be computed using fixed additional depth and fan-in at most n+2. -/
theorem small_count (m : ℕ → ℕ) (hm : PL m) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ {X Y : Type} {d W : ℕ}, n+2 ≤ W →
      ∀ (f : Fin (m n) → X → Y → Bool), (∀ i, RC 0 W d (f i)) →
      ∀ t : ℕ, RC 0 W (d+D) (fun x y => decide (t ≤ ∑ i, (f i x y).toNat)) := by
  obtain ⟨k, hk⟩ := hm
  refine ⟨4*(4*k), ?_⟩
  filter_upwards [hk, SmallCount.branching k] with n hn htree
  obtain ⟨b, hb, hbn, hcap, hw⟩ := htree
  intro X Y d W hW f hf t
  exact SmallCount.padded (4*k) hb (by omega) (by omega) (hn.trans hcap) f hf t

end PHCC

/-!
# Polynomial-width upper bound for centrally periodic families

A perfect hash function preserves a witness of at most u one-bits in
distinct buckets. Counting occupied buckets never increases the weight,
so taking an OR over the family of hashes computes every threshold up to u.
Counting on the polylogarithmic bucket set costs only constant depth.
-/

namespace PHCC

open Finset Filter

namespace Polynomial

variable {X Y : Type} {n m u W D : ℕ}

/-- The bit for bucket b is the OR of the one-bits mapped to b. -/
private def bucket (g : X → Y → Bool) (h : Fin n → Fin m) (b : Fin m)
    (x : Fin n → X) (y : Fin n → Y) : Bool :=
  decide (∃ j, (decide (h j = b) && g (x j) (y j)) = true)

private theorem bucket_count (g : X → Y → Bool) (h : Fin n → Fin m)
    (x : Fin n → X) (y : Fin n → Y) :
    (∑ b, (bucket g h b x y).toNat) =
      #((univ.filter fun i => g (x i) (y i) = true).image h) := by
  have he : (univ.filter fun b => bucket g h b x y = true) =
      (univ.filter fun i => g (x i) (y i) = true).image h := by
    ext b
    simp [bucket, and_comm]
  rw [← he, card_filter]
  refine sum_congr rfl fun b _ => ?_
  cases bucket g h b x y <;> rfl

/-- A perfect hash family detects thresholds by the number of occupied buckets. -/
theorem threshold_image (h : Fin (n+1) → Fin n → Fin m)
    (hh : ∀ U : Finset (Fin n), U.card ≤ u → ∃ i, Set.InjOn (h i) (↑U : Set (Fin n)))
    (S : Finset (Fin n)) {t : ℕ} (ht : t ≤ u) :
    t ≤ S.card ↔ ∃ i, t ≤ (S.image (h i)).card := by
  constructor
  · intro hs
    obtain ⟨U, hsub, hcard⟩ := exists_subset_card_eq hs
    obtain ⟨i, hi⟩ := hh U (hcard.le.trans ht)
    exact ⟨i, hcard.ge.trans ((card_image_of_injOn hi).ge.trans
      (card_le_card (image_subset_image hsub)))⟩
  · rintro ⟨i, hi⟩
    exact hi.trans card_image_le

private theorem bucket_rc [Fintype X] (g : X → Y → Bool)
    (hx : Fintype.card X ≤ W) (hn : n ≤ W) (h : Fin n → Fin m) (b : Fin m) :
    RC 0 W 6 (bucket g h b) := by
  have hc := Upper.anyOf (p := 0) (by simpa using hn : Fintype.card (Fin n) ≤ W)
    (fun i (x : Fin n → X) (y : Fin n → Y) => decide (h i = b) && g (x i) (y i))
    (fun i => Upper.coordinate hx (fun a c => decide (h i = b) && g a c) i)
  convert hc using 1
  funext x y
  simp [bucket]

/-- For one hash, count occupied buckets. OR over all hashes to avoid
collisions on a threshold witness. -/
private theorem threshold [Fintype X] (g : X → Y → Bool)
    (hx : Fintype.card X ≤ W) (hn : n+1 ≤ W)
    (h : Fin (n+1) → Fin n → Fin m)
    (hh : ∀ U : Finset (Fin n), U.card ≤ u → ∃ i, Set.InjOn (h i) (↑U : Set (Fin n)))
    (count : ∀ (f : Fin m → (Fin n → X) → (Fin n → Y) → Bool),
      (∀ i, RC 0 W 6 (f i)) → ∀ t : ℕ, RC 0 W (6+D)
        (fun x y => decide (t ≤ ∑ i, (f i x y).toNat)))
    (t : ℕ) (ht : t ≤ u) :
    RC 0 W (6+D+3) (fun (x : Fin n → X) (y : Fin n → Y) =>
      decide (t ≤ gadgetWeight g x y)) := by
  have hc := Upper.anyOf (by simpa using hn : Fintype.card (Fin (n+1)) ≤ W)
    (fun i (x : Fin n → X) (y : Fin n → Y) =>
      decide (t ≤ ∑ b, (bucket g (h i) b x y).toNat))
    (fun i => count (bucket g (h i)) (bucket_rc g hx (by omega) (h i)) t)
  convert hc using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, bucket_count, Upper.weight_card]
  exact threshold_image h hh _ ht

end Polynomial

/-- Polylogarithmic tails and period one (or two for an XOR gadget)
yield a fixed-depth family. The bound on fan-in is linear. -/
theorem poly_upper_linear {X Y : Type} [Fintype X] (g : X → Y → Bool)
    (F : ℕ → ℕ → Bool) {s : ℕ} (hs : s = 1 ∨ s = 2)
    (hg : s = 2 → IsXorGadget g) (u : ℕ → ℕ) (hu : PL u)
    (hc : ∀ᶠ n in atTop, Central (F n) n (u n) s) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ W, 2*n+2 ≤ W → RC 0 W D (Lift g (F n) n) := by
  have hm : PL (fun n => 2 * (u n)^2 + 2) :=
    ((PL.const 2).mul (hu.pow 2)).add (PL.const 2)
  obtain ⟨D, hD⟩ := small_count _ hm
  refine ⟨6+D+3+8, ?_⟩
  filter_upwards [hc, hD, hu.small, eventually_ge_atTop (Fintype.card X)]
    with n hcen hcount hsmall hsize
  intro W hW
  obtain ⟨h, hh⟩ := perfect_hash n (u n)
  have hw : n + u n + 2 ≤ W := by omega
  have hx : Fintype.card X ≤ W := by omega
  have hn : n+1 ≤ W := by omega
  have count := hcount (X := Fin n → X) (Y := Fin n → Y) (d := 6)
    (W := W) (by omega)
  refine rc_upper_tests g (F n) hs hg hcen hw
    (Polynomial.threshold g hx hn h hh count) ?_
  intro k hk
  have ht := Polynomial.threshold (fun a b => !(g a b)) hx hn h hh count k hk
  simp_rw [Upper.weight_neg g] at ht
  exact ht

/-- The polynomial-fan-in formulation of the same construction. -/
theorem poly_upper {X Y : Type} [Fintype X] (g : X → Y → Bool)
    (F : ℕ → ℕ → Bool) {s : ℕ} (hs : s = 1 ∨ s = 2)
    (hg : s = 2 → IsXorGadget g) (u : ℕ → ℕ) (hu : PL u)
    (hc : ∀ᶠ n in atTop, Central (F n) n (u n) s) :
    ∃ D C : ℕ, ∀ᶠ n in atTop, RC 0 ((n+2)^C) D (Lift g (F n) n) := by
  obtain ⟨D, hD⟩ := poly_upper_linear g F hs hg u hu hc
  refine ⟨D, 2, ?_⟩
  filter_upwards [hD] with n hn
  exact hn _ (by nlinarith)

end PHCC
