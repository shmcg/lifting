module

public import Lifting.FourBit.Algebra.Algebra
public import Lifting.FourBit.Algebra.Selection

/-! The four-bit identity at arbitrary length, with a single sample and
two linear functionals selected after seeing a list of rank-one products. -/

@[expose] public section
noncomputable section
namespace FourBit.Algebra
open Finset

variable {S N J K : Type*} [Field K] [Fintype N] [DecidableEq N] [Fintype J]

theorem pick [Fintype S] [Nonempty S] (q a b : S → ℝ) (C : ℝ)
    (hq : ∀ s, 0 < q s) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (ca : (∑ s, q s * a s) ≤ (∑ s, q s) * C)
    (cb : (∑ s, q s * b s) ≤ (∑ s, q s) * C) :
    ∃ s, a s * b s ≤ C ^ 2 := by
  have hh : ∃ s, a s + b s ≤ C + C := by
    by_contra! h
    have hlt := sum_lt_sum_of_nonempty univ_nonempty
      (fun s _ => mul_lt_mul_of_pos_left (h s) (hq s))
    simp only [mul_add, sum_add_distrib, ← sum_mul] at hlt
    linarith
  obtain ⟨s, hs⟩ := hh
  refine ⟨s, ?_⟩
  nlinarith [sq_nonneg (a s - b s), mul_nonneg (sub_nonneg.mpr hs)
    (show 0 ≤ C+C+(a s+b s) by linarith [ha s,hb s])]

abbrev Word (N : Type*) := N → Pair
abbrev Cube (N : Type*) := N → Bool
abbrev Test (N : Type*) := N → Sample
abbrev Term (N : Type*) := N → R
def rowIndex (s : Test N) (k : Term N) := fun n => ri (s n).2 (k n)
def colIndex (s : Test N) (k : Term N) := fun n => ci (s n).2 (k n)
def E (s : Test N) (k : Term N) : Word N → K := tensor e (Prod.fst ∘ s) (rowIndex s k)
def H (s : Test N) (k : Term N) : Word N → K := tensor h (col ∘ s) (colIndex s k)
def dgr (k : Term N) := (univ.filter (fun n => k n ≠ 0)).card
def charge (l : ℝ) (s : Test N) := ∏ n, wt l (s n)
def MP (l : ℝ) (s : Test N) (k : Term N) :=
  mass (μ l) (Prod.fst ∘ s) (rowIndex s k) * mass (ν l) (col ∘ s) (colIndex s k)

omit [DecidableEq N] in
theorem MP_gain {l : ℝ} (hl : 1 < l) (s : Test N) (k : Term N) :
    l ^ dgr k * MP l s 0 ≤ MP l s k := by
  have h0 : 0 < l := by linarith
  have eq : l ^ dgr k = ∏ n, if k n = 0 then (1:ℝ) else l := by
    unfold dgr
    rw [← prod_const, prod_filter]
    simp only [ne_eq,ite_not]
  rw [eq]
  unfold MP mass
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro n _
    simp only [Function.comp_apply,rowIndex,colIndex,Pi.zero_apply,ri,ci,↓reduceIte]
    have hu : 0 < μ l (s n).1 (s n).2 := wt_pos hl _
    have hv : 0 ≤ ν l (col (s n)) (decide (2 ≤ (s n).2)) := by
      unfold ν; split_ifs <;> positivity
    exact mul_nonneg (by split <;> positivity) (mul_nonneg hu.le hv)
  · intro n _
    simpa [rowIndex,colIndex,ri,ci,target] using gain hl (s n) (k n)

theorem chooseProjection {l : ℝ} (hl : 1 < l) (he : l^6 = l+1)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (u v : J → Word N → K) :
    ∃ (s : Test N) (L T : (Word N → K) →ₗ[K] K),
      L (E s 0) * T (H s 0) = 1 ∧
      (∀ k, k ≠ 0 → L (E s k) * T (H s k) = 0) ∧
      ∀ j k, L (E s k * u j) * T (H s k * v j) ≠ 0 →
        (w j)^2 * l ^ dgr k ≤ (∑ j, w j)^2 := by
  have hq : ∀ s : Test N, 0 < charge l s :=
    fun s => prod_pos (fun _ _ => wt_pos hl _)
  obtain ⟨a,L,ha,ca,pa,da,ta,ka⟩ := one_side (mass (μ l)) (charge l)
    (fun s : Test N => Prod.fst ∘ s) (fun s => Prod.snd ∘ s)
    (law_tensor (μ l) (wt l) Prod.fst Prod.snd (row_law l)) hq
    (tensor e) (tensor ed) (dual_tensor e ed e_dual) w hw u
  obtain ⟨b,T,hb,cb,pb,db,tb,kb⟩ := one_side (mass (ν l)) (charge l)
    (fun s : Test N => col ∘ s) (fun s => target ∘ s)
    (law_tensor (ν l) (wt l) col target (col_law he)) hq
    (tensor h) (tensor hd) (dual_tensor h hd h_dual) w hw v
  obtain ⟨s,hs⟩ := pick (charge l) a b _ hq ha hb ca cb
  have row0 : rowIndex s 0 = Prod.snd ∘ s := by ext n; simp [rowIndex,ri]
  have col0 : colIndex s 0 = target ∘ s := by ext n; simp [colIndex,ci,target]
  have pos : 0 < MP l s 0 := by
    unfold MP; rw [row0,col0]; exact mul_pos (pa s) (pb s)
  have nneg (k : Term N) : 0 ≤ mass (ν l) (col ∘ s) (colIndex s k) := by
    apply prod_nonneg
    intro n _
    have : 0 < l := by linarith
    unfold ν; split_ifs <;> positivity
  refine ⟨s,L s,T s,?_,?_,?_⟩
  · unfold E H
    rw [row0,col0,da,db,one_mul]
  · intro k hk
    by_contra hh
    have hle : MP l s k ≤ MP l s 0 := by
      unfold MP; rw [row0,col0]
      exact mul_le_mul (ta s _ (left_ne_zero_of_mul hh)) (tb s _ (right_ne_zero_of_mul hh))
        (nneg _) (pa _).le
    have hd : 0 < dgr k := by
      apply card_pos.mpr
      obtain ⟨n, eval⟩ := Function.ne_iff.mp hk
      exact ⟨n,mem_filter.mpr ⟨mem_univ _,eval⟩⟩
    exact (not_lt.mpr ((MP_gain hl s k).trans hle))
      (lt_mul_of_one_lt_left pos (one_lt_pow₀ hl hd.ne'))
  · intro j k hne
    refine le_of_mul_le_mul_right ?_ pos
    calc
      _ = (w j)^2 * (l ^ dgr k * MP l s 0) := mul_assoc _ _ _
      _ ≤ (w j)^2 * MP l s k := mul_le_mul_of_nonneg_left (MP_gain hl s k) (sq_nonneg _)
      _ ≤ (a s * b s) * MP l s 0 := by
        have hmul := mul_le_mul (ka s (rowIndex s k) j (left_ne_zero_of_mul hne))
          (kb s (colIndex s k) j (right_ne_zero_of_mul hne)) (mul_nonneg (hw j) (nneg k))
          (mul_nonneg (pa s).le (ha s))
        unfold MP; rw [row0,col0]
        convert hmul using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs pos.le


def pi (x y : Word N) : Cube N := fun n => G (x n) (y n)
def LMask (s : Test N) (x : Word N) : K := ∏ n, leftMask (s n) (x n)
def RMask (s : Test N) (y : Word N) : K := ∏ n, rightMask (s n) (y n)
def coeff (s : Test N) (k : Term N) : K := ∏ n, coef (s n).2 (k n)
def powers (k : Term N) (z : Cube N) : K := ∏ n, shift (k n) (z n)
def width (k : Term N) := (univ.filter (fun n => 2 ≤ k n)).card

omit [DecidableEq N] in
theorem width_le (k : Term N) : width k ≤ dgr k := by
  apply card_le_card
  intro n hn
  exact mem_filter.mpr ⟨mem_univ _, by
    have h := (mem_filter.mp hn).2
    intro hk
    rw [hk] at h
    exact (by decide : ¬ (2:R) ≤ 0) h⟩

omit [DecidableEq N] in
theorem powers_eq (k : Term N) (z : Cube N) :
    (powers k z : K) = ∏ n ∈ univ.filter (fun n => 2 ≤ k n), ((bit (z n) : K) - 1) := by
  simp only [powers, shift, prod_filter, ← not_lt, ite_not]

theorem mask_eq (s : Test N) (x y : Word N) (z : Cube N) :
    (if pi x y = z then (LMask s x : K) * RMask s y else 0) =
      ∑ k : Term N, coeff s k * powers k z * ((E s k x : K) * H s k y) := by
  have p := congrArg (fun f : N → K => ∏ n, f n)
    (funext (fun n => fourLines (K := K) (s n) (x n) (y n) (z n)))
  rw [all_or_zero (fun n => G (x n) (y n) = z n)
      (fun n => (leftMask (s n) (x n) : K) * rightMask (s n) (y n)), Fintype.prod_sum] at p
  simpa only [prod_mul_distrib, LMask, RMask, coeff, powers, E, H, tensor, rowIndex,
    colIndex, Function.comp_apply, pi, funext_iff] using p

def entries (L : (Word N → K) →ₗ[K] K) (x : Word N) := L (Pi.single x 1)

theorem entries_eq (L : (Word N → K) →ₗ[K] K) (u : Word N → K) :
    (∑ x, entries L x * u x) = L u := by
  have h : ∑ x, u x • (Pi.single x 1 : Word N → K) = u := by
    ext y
    simp [Finset.sum_apply, Pi.single_apply]
  have h' := congrArg L h
  simpa [map_sum, entries, mul_comm] using h'

/-- This is a single rank-one weighting for all fibers of the physical matrix. -/
def recover (a b : Word N → K) (M : Word N → Word N → K) (z : Cube N) :=
  ∑ x, ∑ y, (if pi x y = z then a x * b y else 0) * M x y

def termCoeff (s : Test N) (L T : (Word N → K) →ₗ[K] K) (u v : Word N → K) (k : Term N) : K :=
  coeff s k * (L (E s k * u) * T (H s k * v))

theorem expand (s : Test N) (L T : (Word N → K) →ₗ[K] K)
    (u v : Word N → K) (z : Cube N) :
    recover (entries L * LMask s) (entries T * RMask s) (fun x y => u x * v y) z =
      ∑ k : Term N, termCoeff s L T u v k * (powers k z : K) := by
  let f (x y : Word N) (k : Term N) : K :=
    coeff s k * powers k z *
      ((entries L x * (E s k x * u x)) * (entries T y * (H s k y * v y)))
  calc
    _ = ∑ x, ∑ y, ∑ k, f x y k := by
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      calc
        _ = (if pi x y = z then (LMask s x : K) * RMask s y else 0) *
            (entries L x * entries T y * (u x * v y)) := by
          simp only [Pi.mul_apply]; split <;> ring
        _ = _ := by
          rw [mask_eq, sum_mul]
          apply sum_congr rfl; intro k _
          simp only [f]
          ring
    _ = _ := by
      simp_rw [show ∀ x, (∑ y, ∑ k, f x y k) = ∑ k, ∑ y, f x y k from fun _ => sum_comm]
      rw [sum_comm]
      apply sum_congr rfl; intro k _
      unfold termCoeff
      rw [← entries_eq L, ← entries_eq T]
      simp only [f, mul_sum, sum_mul, Pi.mul_apply]
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      ring

/-- For any finite list of row and column factors over any field, one common
rank-one weighting sums to one on every fiber. Each recovered factor is an
explicit sum of shifted multilinear monomials. A nonzero term of width d in
factor j forces wⱼ² ℓ^d ≤ (∑ w)². The positive root ℓ exists by `root`. -/
theorem algebraicRecovery {l : ℝ} (hl : 1 < l) (he : l^6 = l+1)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (u v : J → Word N → K) :
    ∃ (a b : Word N → K) (c : J → Term N → K),
      (∀ z, recover a b (fun _ _ => 1) z = 1) ∧
      (∀ j z, recover a b (fun x y => u j x * v j y) z =
        ∑ k : Term N, c j k *
          ∏ n ∈ univ.filter (fun n => 2 ≤ k n), ((bit (z n) : K) - 1)) ∧
      ∀ j k, c j k ≠ 0 → (w j)^2 * l ^ width k ≤ (∑ j, w j)^2 := by
  obtain ⟨s,L,T,diag,off,bound⟩ := chooseProjection hl he w hw u v
  refine ⟨entries L * LMask s, entries T * RMask s, fun j => termCoeff s L T (u j) (v j),
    ?_, ?_, ?_⟩
  · intro z
    have r := expand s L T 1 1 z
    simp only [Pi.one_apply, one_mul] at r
    rw [r, sum_eq_single (0:Term N)]
    · simp [termCoeff, diag, powers, shift, coeff, coef]
    · intro k _ hk
      simp [termCoeff, off k hk]
    · simp
  · intro j z
    simpa only [powers_eq] using expand s L T (u j) (v j) z
  · intro j k hk
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl.le (width_le k))
      (sq_nonneg _)).trans (bound j k (right_ne_zero_of_mul hk))

end FourBit.Algebra
