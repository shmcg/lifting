module

public import Lifting.PHCC.Amplification
public import Lifting.PHCC.Counting

@[expose] public section

/-!
# Choosing the central counting window

Take m = Z² k and x = Z k, so the natural fluctuation scale √(m k) is
exactly x. The number of translates L depends only on p and the cost B.
-/
namespace PHCC

private theorem window_power (p D x : ℕ) [Fact p.Prime] (hd : 1 ≤ D)
    (hx : 128*p*D ≤ x) :
    ∃ a : ℕ, x < (128*p*D)*p^a ∧ 64*(D*p^a) ≤ x := by
  have hp := (Fact.out : p.Prime)
  let C := 128*p*D
  have hC : 0 < C := by unfold C; have := hp.pos; positivity
  obtain ⟨a,ha,hb⟩ := prime_cover p (x/C) hp
  refine ⟨a,(Nat.lt_mul_div_succ x hC).trans_le (Nat.mul_le_mul_left C ha),?_⟩
  have hmc : C*(x/C+1) ≤ 2*x := by
    rw [Nat.mul_add, Nat.mul_one]
    have hm := Nat.mul_div_le x C
    change C ≤ x at hx
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p by have := hp.pos; positivity)
  calc
    (2*p) * (64*(D*p^a)) = C * p^a := by unfold C; ring
    _ ≤ C * (p * (x/C+1)) := Nat.mul_le_mul_left _ hb
    _ = p * (C * (x/C+1)) := by ring
    _ ≤ p * (2*x) := Nat.mul_le_mul_left _ hmc
    _ = 2*p*x := by ring

private theorem window_size {L x q : ℕ} (hl : 16*L ≤ x) (hx : 16 ≤ x)
    (hq : 64*q ≤ x) : 2*q*L ≤ 2^(x/4) := by
  calc
    _ ≤ 2 * (2^q) * (2^L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) Nat.lt_two_pow_self.le
    _ = 2^(1+q+L) := by rw [pow_add, pow_add, pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The window covers the likely overlaps while leaving room for all
pads. The final two terms bound the costs of masking and summing. -/
theorem counting_window (p B : ℕ) [Fact p.Prime] :
    ∃ L Z₀ : ℕ, 1 ≤ L ∧ 64 ≤ Z₀ ∧ ∀ (k Z : ℕ), 1 ≤ k → Z₀ ≤ Z →
      let m := Z^2*k
      ∃ a u T : ℕ,
        let q := p^a
        let h := (2*B+4)*q + Nat.sqrt (m*(64*k))/4096
        1 ≤ T ∧ 4*T ≤ m ∧ 64*m*(64*k+1) ≤ T^2 ∧ u+q*L ≤ m/2+1 ∧
        (∀ w : ℕ, Nat.dist (4*w) m ≤ 4*T → u ≤ w ∧ w < u+q*L) ∧
        8*h ≤ Z*k ∧ q ≤ Z*k ∧ 2*q*L ≤ 2^(Z*k/4) := by
  let D := 2*B+4
  let C := 128*p*D
  let L := 500*C
  have hd : 1 ≤ D := by unfold D; omega
  have hc : 1 ≤ C := by
    have hp := (Fact.out : p.Prime).pos
    unfold C
    exact Nat.succ_le_of_lt (by positivity)
  have hl : 1 ≤ L := by unfold L; omega
  refine ⟨L,16*L+20000,hl,by omega,?_⟩
  intro k Z hk hz
  let m := Z^2*k
  let x := Z*k
  have hx : Z ≤ x := Nat.le_mul_of_pos_right _ hk
  have hxC : C ≤ x := by unfold L at hz; omega
  obtain ⟨a,ha,hb⟩ := window_power p D x hd hxC
  let q := p^a
  change x < C*q at ha
  change 64*(D*q) ≤ x at hb
  have hq : 64*q ≤ x := by have := Nat.le_mul_of_pos_left q hd; omega
  have hbig : (16*L+20000)*x ≤ m := by
    unfold m x
    rw [pow_two,mul_assoc Z]
    exact Nat.mul_le_mul_right _ hz
  have hwide : 500*x ≤ q*L := by
    unfold L
    rw [show q*(500*C) = 500*(C*q) by ring]
    exact Nat.mul_le_mul_left _ ha.le
  have hnarrow : 16*(q*L) ≤ m := by
    calc
      _ = 16*L*q := by ring
      _ ≤ (16*L+20000)*x := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ m := hbig
  have hmass : 20000*x ≤ m :=
    (Nat.mul_le_mul_right x (show 20000 ≤ 16*L+20000 by omega)).trans hbig
  have hsqrt : Nat.sqrt (m*(64*k)) = 8*x := by
    rw [show m*(64*k) = (8*x)^2 by unfold m x; ring, Nat.sqrt_eq']
  refine ⟨a, m/4-100*x, 100*x, ?_⟩
  change 1 ≤ 100*x ∧ 4*(100*x) ≤ m ∧ 64*m*(64*k+1) ≤ (100*x)^2 ∧
    m/4-100*x+q*L ≤ m/2+1 ∧
    (∀ w : ℕ, Nat.dist (4*w) m ≤ 4*(100*x) → m/4-100*x ≤ w ∧ w < m/4-100*x+q*L) ∧
    8*(D*q + Nat.sqrt (m*(64*k))/4096) ≤ x ∧ q ≤ x ∧ 2*q*L ≤ 2^(x/4)
  rw [hsqrt]
  refine ⟨by omega,by omega,?_,by omega,?_,by omega,by omega,
    window_size (by omega) (by omega) hq⟩
  · have hmk : m*k = x^2 := by unfold m x; ring
    have hm := Nat.le_mul_of_pos_right m hk
    nlinarith only [hmk, hm, Nat.zero_le m]
  · intro w h
    unfold Nat.dist at h
    omega

end PHCC

/-!
# Decoding short translated windows one residue at a time

Choose a separate list of input pairs for each residue. Approximating a
window on its own list charges errors only for the shifts in that window.
The masks are tested simultaneously. Their rank cost is paid in every
summand but their error cost is paid just once.
-/

namespace PHCC

open Finset
variable {K : Type} [Field K] [DecidableEq K]
variable {m n q L J s R k h t a u : ℕ} {F : ℕ → Bool}

namespace ShiftDecode

/-- The smallest integer at least u in a given residue class. -/
private def first (u q r : ℕ) : ℕ := u + (r + q - u % q) % q

private theorem first_lt (hq : 0 < q) (u r : ℕ) : first u q r < u + q :=
  Nat.add_lt_add_left (Nat.mod_lt _ hq) _

private theorem decompose (hq : 0 < q) {w r : ℕ} (hr : w % q = r)
    (hl : u ≤ w) (hu : w < u + q*L) :
    ∃ z : Fin L, w = first u q r + q*z.val := by
  subst r
  have hm : w % q + q ≡ w [MOD q] := by simp [Nat.ModEq]
  have huq := Nat.mod_lt u hq
  have he : (w % q + q - u % q) % q = (w-u) % q :=
    Nat.ModEq.sub (by omega) hl hm (Nat.mod_modEq u q)
  have ht : (w-u)/q < L := (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm]; omega)
  refine ⟨⟨_,ht⟩, ?_⟩
  simp only [first, he, Nat.add_assoc, Nat.mod_add_div]
  omega

/-- Add the errors within a single restricted list. -/
private theorem on_list {I : Type} [Fintype I] (x y : I → Bits m)
    (P : I → Prop) [DecidablePred P]
    (f : Fin J → Bits m → Bits m → Bool) (c : Fin J → K)
    (T : Matrix (Bits m) (Bits m) K)
    (hval : ∀ z, P z → ∑ i, c i * ((f i (x z) (y z)).toNat : K) = T (x z) (y z))
    (hf : ∀ i, ListApprox K (f i) t R)
    (hL : 0 < L) (hJ : J ≤ L) (ht : 2^k * L ≤ 2^t) :
    ∃ B : Matrix (Bits m) (Bits m) K, B.rank ≤ L * 2^R ∧
      2^k * (∑ z, if P z ∧ B (x z) (y z) ≠ T (x z) (y z) then 1 else 0) ≤
        Fintype.card I := by
  choose A hA using fun i => hf i x y
  let B := ∑ i, c i • A i
  let E := fun (i : Fin J) (z : I) =>
    if A i (x z) (y z) = ((f i (x z) (y z)).toNat : K) then 0 else (1 : ℕ)
  refine ⟨B, (rank_sum_smul A c (2^R) (fun i => (hA i).1)).trans
    (Nat.mul_le_mul_right _ (by simpa using hJ)), ?_⟩
  have hz (z : I) : (if P z ∧ B (x z) (y z) ≠ T (x z) (y z) then 1 else 0)
      ≤ ∑ i, E i z := by
    split
    · rename_i hw
      by_cases he : ∀ i, A i (x z) (y z) = ((f i (x z) (y z)).toNat : K)
      · exfalso
        apply hw.2
        simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, he]
        exact hval z hw.1
      · push Not at he
        obtain ⟨i,hi⟩ := he
        have hi' : E i z = 1 := ite_eq_right hi
        exact hi'.ge.trans (single_le_sum (fun j _ => Nat.zero_le (E j z)) (mem_univ i))
    · exact Nat.zero_le _
  refine (Nat.mul_le_mul_left _ (sum_le_sum fun z _ => hz z)).trans ?_
  apply Nat.le_of_mul_le_mul_left (c := L) _ hL
  rw [← Nat.mul_assoc, Nat.mul_comm L (2^k), sum_comm]
  refine (Nat.mul_le_mul_right _ ht).trans ?_
  rw [Finset.mul_sum]
  refine (sum_le_sum (fun i _ => (hA i).2)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hJ

/-- Averaging over the disjoint residue classes loses no factor q. -/
private theorem union_fibers {I : Type} [Fintype I] (ρ : I → Fin q)
    (E : Fin q → I → ℕ)
    (hE : ∀ r, 2^k * (∑ z : {z // ρ z = r}, E r z.val) ≤
      Fintype.card {z // ρ z = r}) :
    2^k * (∑ z, E (ρ z) z) ≤ Fintype.card I := by
  have hc := Fintype.sum_fiberwise ρ (fun _ => (1 : ℕ))
  simp only [sum_const, card_univ, smul_eq_mul, Nat.mul_one] at hc
  rw [← Fintype.sum_fiberwise ρ (fun z => E (ρ z) z), Finset.mul_sum, ← hc]
  refine sum_le_sum fun r _ => ?_
  have he (z : {z // ρ z = r}) : E (ρ z.val) z.val = E r z.val := by rw [z.property]
  simp_rw [he]
  exact hE r

private abbrev Pair (m : ℕ) := Bits m × Bits m

private def residue (hq : 0 < q) (z : Pair m) : Fin q :=
  ⟨bitOverlap z.1 z.2 % q, Nat.mod_lt _ hq⟩

private def inRange (u q L : ℕ) (z : Pair m) : Prop :=
  u ≤ bitOverlap z.1 z.2 ∧ bitOverlap z.1 z.2 < u+q*L

private instance (z : Pair m) : Decidable (inRange u q L z) := by
  unfold inRange
  infer_instance

/-- Combine one receiver for each residue using approximate masks. The error
bound includes the mask error, the interval tail, and the active receiver. -/
private theorem combine (hq : 0 < q) (T : Matrix (Bits m) (Bits m) K)
    (M : ℕ → Matrix (Bits m) (Bits m) K)
    (hm : ∀ r, r < q → (M r).rank ≤ 2^h)
    (he : 2^k * (∑ z : Pair m, if (∀ r : Fin q,
      M r.val z.1 z.2 = if bitOverlap z.1 z.2 % q = r.val then 1 else 0)
        then 0 else 1) ≤ Fintype.card (Pair m))
    (hi : 2^k * (∑ z : Pair m, if inRange u q L z then 0 else 1) ≤ Fintype.card (Pair m))
    (B : Fin q → Matrix (Bits m) (Bits m) K)
    (hr : ∀ r, (B r).rank ≤ L*2^R)
    (hb : ∀ r, 2^k * (∑ z : {z : Pair m // residue hq z = r},
      if inRange u q L z.val ∧ B r z.val.1 z.val.2 ≠ T z.val.1 z.val.2 then 1 else 0)
        ≤ Fintype.card {z : Pair m // residue hq z = r}) :
    ∃ A : Matrix (Bits m) (Bits m) K, A.rank ≤ q*L*2^(R+h) ∧
      2^k * supportCount (T-A) ≤ 3*2^(2*m) := by
  let V := fun r : Fin q => Matrix.of fun x y => M r.val x y * B r x y
  let A := ∑ r, V r
  have hV (r : Fin q) : (V r).rank ≤ L*2^(R+h) := by
    refine (rk_pointwise_mul (M r.val) (B r)).trans ?_
    refine (Nat.mul_le_mul (hm _ r.isLt) (hr r)).trans ?_
    rw [pow_add]; exact (by ring : 2^h*(L*2^R) = L*(2^R*2^h)).le
  refine ⟨A, ?_, ?_⟩
  · have hA := rank_sum_smul V (fun _ => (1 : K)) _ hV
    simpa only [A, one_smul, Fintype.card_fin, Nat.mul_assoc] using hA
  let good := fun z : Pair m => ∀ r : Fin q,
    M r.val z.1 z.2 = if bitOverlap z.1 z.2 % q = r.val then 1 else 0
  let _ : DecidablePred good := fun z => by unfold good; infer_instance
  have read (z : Pair m) (hg : good z) : A z.1 z.2 = B (residue hq z) z.1 z.2 := by
    unfold A
    rw [Matrix.sum_apply, Fintype.sum_eq_single (residue hq z)]
    · change M (residue hq z).val z.1 z.2 * _ = _
      rw [hg (residue hq z), ite_eq_left (by rfl), one_mul]
    · intro r hne
      have hn : bitOverlap z.1 z.2 % q ≠ r.val := fun h => hne (Fin.ext h.symm)
      simp only [V, Matrix.of_apply, hg r, ite_eq_right hn, zero_mul]
  let E := fun (r : Fin q) (z : Pair m) =>
    if inRange u q L z ∧ B r z.1 z.2 ≠ T z.1 z.2 then 1 else (0 : ℕ)
  have total := union_fibers (residue hq) E hb
  have bound : supportCount (T-A) ≤ ∑ z : Pair m,
      ((if good z then 0 else 1) + (if inRange u q L z then 0 else 1) +
        E (residue hq z) z) := by
    unfold supportCount
    rw [card_filter]
    refine sum_le_sum fun z _ => ?_
    split
    · rename_i hbad
      by_cases hg : good z
      · by_cases hin : inRange u q L z
        · have hn : B (residue hq z) z.1 z.2 ≠ T z.1 z.2 := by
            intro h
            apply hbad
            rw [Matrix.sub_apply, read z hg, h, sub_self]
          simp [E, hg, hin, hn]
        · rw [ite_eq_right hin]; omega
      · rw [ite_eq_right hg]; omega
    · exact Nat.zero_le _
  refine (Nat.mul_le_mul_left _ bound).trans ?_
  rw [sum_add_distrib, sum_add_distrib, Nat.mul_add, Nat.mul_add]
  refine (Nat.add_le_add (Nat.add_le_add he hi) total).trans ?_
  have hcard : Fintype.card (Pair m) = 2^(2*m) := by simp [Pair, Bits, two_mul, pow_add]
  rw [hcard]; omega

/-- Subtract the first representative from each start in the window. On
this residue class the remaining displacement is an integral step count. -/
private theorem one_residue (hs : s=1 ∨ s=2) (hq : 0 < q) (hL : 0 < L)
    (hu : u+q*L ≤ m/2+1) (ht : 2^k*L ≤ 2^t)
    (hlist : ∀ j, m ≤ j → j ≤ n-2*m →
      ListApprox K (fun x y : Bits m => F (j+s*bitOverlap x y)) t R)
    (z : K) (j : Fin J → ℕ) (b : Fin J → K) (hJ : J ≤ L)
    (hj : ∀ i, 2*m ≤ j i ∧ j i ≤ n-2*m)
    (hwin : ∀ v : Fin L,
      ∑ i, b i * ((F (j i + s*q*v.val)).toNat : K) = (z^q)^v.val)
    (r : Fin q) :
    ∃ B : Matrix (Bits m) (Bits m) K, B.rank ≤ L*2^R ∧
      2^k * (∑ w : {w : Pair m // residue hq w = r},
        if inRange u q L w.val ∧ B w.val.1 w.val.2 ≠ kernelMat m z w.val.1 w.val.2
          then 1 else 0) ≤ Fintype.card {w : Pair m // residue hq w = r} := by
  let α := first u q r.val
  have hα : s*α ≤ m := by
    have ha : α < u + q := first_lt hq _ _
    have hqL := Nat.le_mul_of_pos_right q hL
    rcases hs with rfl|rfl <;> omega
  let f := fun i (x y : Bits m) => F (j i - s*α + s*bitOverlap x y)
  have hf (i : Fin J) : ListApprox K (f i) t R :=
    hlist (j i - s*α) (by have := (hj i).1; omega) (by have := (hj i).2; omega)
  apply on_list (fun w : {w : Pair m // residue hq w = r} => w.val.1)
    (fun w => w.val.2) (fun w => inRange u q L w.val) f
    (fun i => z^α*b i) (kernelMat m z) _ hf hL hJ ht
  intro w hw
  have hres : bitOverlap w.val.1 w.val.2 % q = r.val :=
    congrArg Fin.val w.property
  obtain ⟨v,hv⟩ := decompose hq hres hw.1 hw.2
  change bitOverlap w.val.1 w.val.2 = α + q*v.val at hv
  have hval (i : Fin J) : f i w.val.1 w.val.2 = F (j i + s*q*v.val) := by
    unfold f
    rw [hv, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.sub_add_cancel
      (show s*α ≤ j i by have := (hj i).1; omega)]
  calc
    _ = z^α * ∑ i, b i * ((F (j i + s*q*v.val)).toNat : K) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hval, mul_assoc]
    _ = kernelMat m z w.val.1 w.val.2 := by
      rw [hwin, kernelMat, Matrix.of_apply, hv, pow_add, pow_mul]

end ShiftDecode

/-- Recover an exponential kernel from short windows and approximate
residue masks, unless the profile is already periodic on its center.
The loss in error is a factor of three, independent of q. -/
theorem shift_decode [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hs : s=1 ∨ s=2) (hm0 : 0 < m) (hq : 0 < q) (hL : 0 < L)
    (ha : L ≤ p^a) (hu : u+q*L ≤ m/2+1) (ht : 2^k*L ≤ 2^t)
    (hlist : ∀ j, m ≤ j → j ≤ n-2*m →
      ListApprox K (fun x y : Bits m => F (j+s*bitOverlap x y)) t R)
    (M : ℕ → Matrix (Bits m) (Bits m) K) (hm : ∀ r, r<q → (M r).rank ≤ 2^h)
    (he : 2^k * (∑ z : Bits m × Bits m, if (∀ r : Fin q,
      M r.val z.1 z.2 = if bitOverlap z.1 z.2 % q = r.val then 1 else 0)
        then 0 else 1) ≤ Fintype.card (Bits m × Bits m))
    (hi : 2^k * (∑ z : Bits m × Bits m,
      if u ≤ bitOverlap z.1 z.2 ∧ bitOverlap z.1 z.2 < u+q*L
        then 0 else 1) ≤ Fintype.card (Bits m × Bits m)) :
    Central F n (5*m) (s*q*p^a) ∨
      ∃ (c : K) (A : Matrix (Bits m) (Bits m) K), c ≠ 0 ∧ c ≠ 1 ∧
        A.rank ≤ q*L*2^(R+h) ∧ 2^k*supportCount (kernelMat m c - A) ≤ 3*2^(2*m) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rcases window_alternative (fun j => ((F j).toNat : K)) L (s*q) (2*m) (n-2*m) p a ha
    with ⟨c,J,j,b,hc,hc',hJ,hj,hwin⟩ | hper
  · right
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq c hq
    have hz0 : z ≠ 0 := fun he => hc (by rw [← hz, he, zero_pow hq.ne'])
    have hz1 : z ≠ 1 := fun he => hc' (by rw [← hz, he, one_pow])
    rw [← hz] at hwin
    choose B hB using ShiftDecode.one_residue hs hq hL hu ht hlist z j b hJ hj hwin
    obtain ⟨A,hr,he'⟩ := ShiftDecode.combine (L := L+1) (R := R) (u := u)
      hq (kernelMat m z) M hm he hi B (fun r => (hB r).1) (fun r => (hB r).2)
    exact ⟨z,A,hz0,hz1,hr,he'⟩
  · left
    have hlen : s*q*(L+1) ≤ 3*m := by
      change u+q*(L+1) ≤ m/2+1 at hu
      rw [Nat.mul_assoc]
      rcases hs with rfl|rfl <;> omega
    intro j hj hj'
    have he' := hper j (by omega) (by omega)
    cases h1 : F j <;> cases h2 : F (j + s*q*p^a) <;>
      simp_all only [Bool.toNat_false, Bool.toNat_true, Nat.cast_one, Nat.cast_zero,
        zero_ne_one, one_ne_zero]

end PHCC

/-! Quantitative extraction of a central period. The same scale controls
the rank threshold, window length and cost of later correcting the tails. -/

namespace PHCC

private theorem digit_cost (K : Type) [Field K] {m : ℕ} (i : Fin m) :
    BinCost K 0 (fun x y : Bits m => (x i && y i).toNat) := by
  intro j
  rw [zero_mul,pow_zero]
  cases j with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one]
    exact rk_ones
  | succ j =>
    cases j with
    | zero =>
      have he : ∀ a b : Bool, (((a && b).toNat.choose 1 : ℕ) : K) =
          (a.toNat:K) * b.toNat := by
        intro a b
        cases a <;> cases b <;> simp
      simp only [he]
      exact rk_rect (fun x : Bits m => ((x i).toNat:K)) (fun y : Bits m => ((y i).toNat:K))
    | succ j =>
      have he : ∀ b : Bool, b.toNat.choose (j+2) = 0 := by
        intro b
        apply Nat.choose_eq_zero_of_lt
        cases b <;> simp
      simp only [he, Nat.cast_zero]
      simpa using (rk_rect (fun _ : Bits m => (0:K)) (fun _ : Bits m => (0:K)))

/-- One approximation works for every residue. -/
theorem modular_overlap (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {B : ℕ} (hb : 8 ≤ B) (hB : 4 * Count.gap p B ^ 2 ≤ 2^B)
    (m k a : ℕ) (hk : 1 ≤ k) :
    Joint K ((2*B+4)*p^a + Nat.sqrt (m*k)/4096) k
      (fun x y : Bits m => bitOverlap x y % p^a) := by
  have h := (Count.counting K p (Bits m) (Bits m) hb hB m).1 0 k _
    hk (digit_cost K) a
  simpa only [bitOverlap, Count.M, Count.width, zero_add,one_mul] using h

private theorem interval_good {m k T u w : ℕ}
    (ht : 1 ≤ T) (htm : 4*T ≤ m) (htk : 64*m*(k+1) ≤ T^2)
    (hi : ∀ v : ℕ, Nat.dist (4*v) m ≤ 4*T → u ≤ v ∧ v < w) :
    2^k * (∑ z : Bits m × Bits m,
      if u ≤ bitOverlap z.1 z.2 ∧ bitOverlap z.1 z.2 < w then 0 else 1) ≤
      Fintype.card (Bits m × Bits m) := by
  refine le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_))
    (overlap_tail htm htk ht)
  intro z _
  by_cases h : Nat.dist (4 * bitOverlap z.1 z.2) m ≤ 4*T
  · exact (ite_eq_left (hi _ h)).le.trans (Nat.zero_le _)
  · rw [ite_eq_right h]
    split <;> omega

private theorem scale_rank {q L R h z : ℕ} (h₁ : 2*q*L ≤ 2^(z/4))
    (h₂ : 8*h ≤ z) (h₃ : 8*R ≤ z) : q*L*2^(R+h) ≤ 2^z := by
  have ha : q*L ≤ 2*q*L := Nat.mul_le_mul_right _ (by omega)
  apply (Nat.mul_le_mul_right _ (ha.trans h₁)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem scale_err {k L : ℕ} (hk : 1 ≤ k) :
    2^(64*k)*L ≤ (2:ℕ)^((64+L)*k) := by
  rw [add_mul, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hk)))

/-- For each sufficiently large integer scale Z, a log-rank budget
proportional to Zk forces period s times a power of p of order at most Zk
away from the outer 5 Z²k layers at each end. -/
theorem quantitative_period (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C Z₀ L : ℕ, 64 ≤ Z₀ ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {g : X → Y → Bool} {F : ℕ → Bool} {n s r k Z : ℕ},
      DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      1 ≤ k → Z₀ ≤ Z → 8*(rankBoostCost (64+L)*(r+3)) ≤ Z*k →
      PRankAt p r k (Lift g F n) →
      ∃ a, p^a ≤ C*(Z*k) ∧ Central F n (5*(Z^2*k)) (s*p^a) := by
  classical
  obtain ⟨K,hK,hAlg,hChar,hPrice⟩ := geo
  obtain ⟨B,hb,hB⟩ := Count.bigBlock p
  obtain ⟨L,Z₀,hL,hZ₀,hw⟩ := counting_window p B
  obtain ⟨b,hb',_⟩ := prime_cover p L Fact.out
  refine ⟨p^b,Z₀,L,hZ₀,?_⟩
  intro X Y _ _ g F n s r k Z hg hs hx hk hz hr h
  let m := Z^2*k
  have hZ := hZ₀.trans hz
  have hm : 64 ≤ m := hZ.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) Z).trans
    (Nat.le_mul_of_pos_right _ hk))
  obtain ⟨a,u,T,ht,htm,htk,hu,hi,hh,hq,hqL⟩ := hw k Z hk hz
  refine ⟨a+b,by rw [pow_add,mul_comm]; exact Nat.mul_le_mul_left _ hq, ?_⟩
  by_cases hn : 2*m ≤ n
  · obtain ⟨e,hlist⟩ := h.padded K hg hs hx hn (64+L)
    have hmask := modular_overlap K p hb hB m (64*k) a (by omega)
    obtain ⟨M,hM,he⟩ := hmask.masks (p^a)
    have hqp : 0 < p^a := pow_pos (Fact.out : p.Prime).pos _
    rcases shift_decode (p := p) hs (by omega : 0 < m) hqp hL
        (Nat.le_of_succ_le hb') hu (scale_err hk) hlist M hM he
        (interval_good ht htm htk hi) with hc | ⟨c,A,hc0,hc1,hA,he'⟩
    · rw [pow_add,← mul_assoc s]
      exact undo_orient hc
    · obtain ⟨P,hP⟩ := hPrice m hm c hc0 hc1
      exact ((sharp_rigid rfl hZ hk hP A he').not_ge
        (hA.trans (scale_rank hqL hh hr))).elim
  · change Central F n (5*m) _
    intro j hj hj'
    omega

end PHCC
