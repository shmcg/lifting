module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Lifting.PHCC.Circuits

/-! The price hypothesis and the rigidity bound for the padded overlap kernel. -/

@[expose] public section

/- Section 2. Prices are allowed to be minus infinity, in particular for
the zero matrix. The only geometric input is the explicit PriceRules hypothesis. -/
namespace PHCC

noncomputable section
open Real

variable {ι F : Type*} [Fintype ι] [Field F]

def supportCount (A : Matrix ι ι F) : ℕ := by
  classical
  exact (Finset.univ.filter fun ij : ι × ι => A ij.1 ij.2 ≠ 0).card

def axisPrice (n : ℕ) (u : ℝ) : WithBot ℝ :=
  if n = 0 then ⊥ else ↑(u * Real.logb 2 n)

structure PriceRules (m : ℝ) (K : Matrix ι ι F)
    (P : Matrix ι ι F → ℝ → ℝ → WithBot ℝ) : Prop where
  split : ∀ A u v a b, 0 ≤ u → 0 ≤ v → 0 ≤ a → 0 ≤ b →
    P A (u+a) (v+b) ≤ P A u v + P A a b
  support : ∀ A u, 0 ≤ u → P A u 0 = axisPrice (supportCount A) u
  rank : ∀ A v, 0 ≤ v → P A 0 v = axisPrice A.rank v
  upper : ∀ A u v, 0 ≤ u → 0 ≤ v → P A u v ≤ ↑(m * (u + √(u^2 + v^2)))
  attained : ∀ u v, 0 ≤ u → 0 ≤ v → P K u v = ↑(m * (u + √(u^2 + v^2)))
  sum : ∀ A B u v, 0 ≤ u → 0 ≤ v →
    P (A+B) u v ≤ max (P A u v) (P B u v) + ↑(u+v)

private lemma axis_le {n : ℕ} {u t : ℝ} (hu : 0 ≤ u) (hn : (n : ℝ) ≤ (2:ℝ)^t) :
    axisPrice n u ≤ ↑(u*t) := by
  unfold axisPrice
  split
  · exact bot_le
  · apply WithBot.coe_le_coe.mpr
    apply mul_le_mul_of_nonneg_left _ hu
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mpr hn

/-- Rigidity for a matrix attaining the extremal price. The support bound
is the allowed fraction times the number 2^(2m) of entries. -/
theorem price_rigidity {m H : ℝ} {K : Matrix ι ι F}
    {P : Matrix ι ι F → ℝ → ℝ → WithBot ℝ} (rules : PriceRules m K P)
    (hH : 1 ≤ H) (hrange : H ≤ m/64) (A : Matrix ι ι F)
    (herr : (supportCount (K-A) : ℝ) ≤ (2:ℝ)^(2*m-32*H)) :
    (2:ℝ)^√(m*H) < (A.rank : ℝ) := by
  by_contra! hr
  have hm : 0 < m := by linarith
  have hp : 0 < H := by linarith
  let v := 4 * √(H/m)
  have hv : 0 ≤ v := by unfold v; positivity
  have hsq : m*v^2 = 16*H := by
    unfold v
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hv2 : v^2 ≤ 1/4 := by
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith
  have hvsmall : v ≤ 1/2 := by nlinarith
  have hprod : v*√(m*H) = 4*H := by
    unfold v
    rw [mul_assoc, ← Real.sqrt_mul (by positivity),
      show H/m*(m*H) = H^2 by field_simp, Real.sqrt_sq hp.le]
  have hlo : 1+7/16*v^2 ≤ √(1+v^2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_le_mul_of_nonneg_right hv2 (sq_nonneg v), sq_nonneg v]
  have hhi : √((1/2)^2+v^2) ≤ 1/2+v^2 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [sq_nonneg (v^2)]
  have hK : (↑(2*m+7*H) : WithBot ℝ) ≤ P K 1 v := by
    rw [rules.attained 1 v (by norm_num) hv, WithBot.coe_le_coe, one_pow]
    linarith only [hsq, mul_le_mul_of_nonneg_left hlo hm.le]
  have hA : P A 1 v ≤ ↑(2*m+4*H) := by
    have hs := rules.split A 1 0 0 v (by norm_num) le_rfl le_rfl hv
    rw [add_zero, zero_add, rules.rank A v hv] at hs
    refine hs.trans ((add_le_add (rules.upper A 1 0 (by norm_num) le_rfl)
      (axis_le hv hr)).trans ?_)
    rw [← WithBot.coe_add, WithBot.coe_le_coe, hprod]
    norm_num
    linarith
  have hB : P (K-A) 1 v ≤ ↑(2*m+4*H) := by
    have hh : (0:ℝ) ≤ 1/2 := by norm_num
    have hs := rules.split (K-A) (1/2) 0 (1/2) v hh le_rfl hh hv
    rw [show (1:ℝ)/2+1/2 = 1 by norm_num, zero_add, rules.support _ _ hh] at hs
    refine hs.trans ((add_le_add (axis_le hh herr)
      (rules.upper _ _ _ hh hv)).trans ?_)
    rw [← WithBot.coe_add, WithBot.coe_le_coe]
    linarith only [hsq, hp, mul_le_mul_of_nonneg_left hhi hm.le]
  have hs := rules.sum A (K-A) 1 v (by norm_num) hv
  rw [add_sub_cancel] at hs
  have hc := hK.trans (hs.trans (add_le_add_left (max_le hA hB) _))
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at hc
  linarith

end
end PHCC

/-!
From a finite rectangle circuit to a sequence of padded circuits. All sizes,
depths and error estimates here are uniform in the alphabet of the gadget.
-/
namespace PHCC
open Finset
abbrev Bits (n : ℕ) := Fin n → Bool

theorem RC.pull {X Y X' Y' : Type} {f : X → Y → Bool} {p W d : ℕ}
    (h : RC p W d f) (A : X' → X) (B : Y' → Y) :
    RC p W d (fun x y => f (A x) (B y)) := by
  induction h with
  | rect d u v => exact .rect _ (u ∘ A) (v ∘ B)
  | neg _ ih => exact .neg ih
  | conj h f _ ih => exact .conj h (fun i x y => f i (A x) (B y)) ih
  | modp h hp f _ ih => exact .modp h hp (fun i x y => f i (A x) (B y)) ih
  | pad _ ih => exact .pad ih

theorem RC.allow {X Y : Type} {f : X → Y → Bool} {p W d : ℕ}
    (h : RC 0 W d f) : RC p W d f := by
  induction h with
  | rect d u v => exact .rect _ u v
  | neg _ ih => exact .neg ih
  | conj h f _ ih => exact .conj h f ih
  | modp _ hp _ _ _ => exact (hp rfl).elim
  | pad _ ih => exact .pad ih

theorem RC.widen {X Y : Type} {f : X → Y → Bool} {p W W' d : ℕ}
    (h : RC p W d f) (hw : W ≤ W') : RC p W' d f := by
  induction h with
  | rect d u v => exact .rect _ u v
  | neg _ ih => exact .neg ih
  | conj h f _ ih => exact .conj (h.trans hw) f ih
  | modp h hp f _ ih => exact .modp (h.trans hw) hp f ih
  | pad _ ih => exact .pad ih

theorem overlap_le {m} (x y : Bits m) : bitOverlap x y ≤ m := by
  unfold bitOverlap
  calc
    _ ≤ ∑ _ : Fin m, 1 := Finset.sum_le_sum (fun i _ => by cases x i && y i <;> decide)
    _ = m := by simp

def orient (F : ℕ → Bool) (n : ℕ) (e : Bool) (j : ℕ) : Bool :=
  if e then F (n-j) else F j

theorem undo_orient {F : ℕ → Bool} {n u q : ℕ} {e : Bool}
    (h : Central (orient F n e) n u q) : Central F n u q := by
  cases e with
  | false => exact h
  | true =>
    intro j hj hj'
    have he := h (n-(j+q)) (by omega) (by omega)
    simp only [orient, ite_true, show n - (n-(j+q)) = j+q by omega,
      show n - (n-(j+q)+q) = j by omega] at he
    exact he.symm

theorem lift_flipped {X Y : Type} (g : X → Y → Bool) (F : ℕ → Bool) (n : ℕ)
    (e : Bool) (x : Fin n → X) (y : Fin n → Y) :
    orient F n e (gadgetWeight (fun a b => g a b ^^ e) x y) = Lift g F n x y := by
  cases e with
  | false => simp [orient, Lift, gadgetWeight]
  | true =>
    have add : gadgetWeight g x y + gadgetWeight (fun a b => g a b ^^ true) x y = n := by
      unfold gadgetWeight
      rw [← Finset.sum_add_distrib]
      have he : ∀ t : Bool, t.toNat + (t ^^ true).toNat = 1 := by decide
      simp only [he, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    simp only [orient,ite_true,Lift]
    congr 1; omega

def Padded (p W d m s : ℕ) (F : ℕ → Bool) (j : ℕ) : Prop :=
  RC p W d (fun x y : Bits m => F (j+s*bitOverlap x y))

theorem padded_circuits {X Y : Type} {g : X → Y → Bool} (hg : DependsOnBoth g)
    {p W d n m s : ℕ} {F : ℕ → Bool} (hs : s = 1 ∨ s = 2)
    (hxor : s = 2 ↔ IsXorGadget g) (h : RC p W d (Lift g F n)) :
    ∃ e : Bool, ∀ j, m ≤ j → j + 2*m ≤ n → Padded p W d m s (orient F n e) j := by
  obtain ⟨s',e,hs',hg',hp⟩ := gadget_padded_reduction g hg
  have : s' = s := by have := hg'.trans hxor.symm; omega
  subst s'
  refine ⟨e, fun j hj hn => ?_⟩
  obtain ⟨A,B,he⟩ := hp m n j hj hn
  have hfun : (fun x y : Bits m => orient F n e (j+s*bitOverlap x y)) =
      fun x y => Lift g F n (A x) (B y) := by
    funext x y; rw [← he x y, lift_flipped]
  unfold Padded
  rw [hfun]
  exact h.pull A B

def kernelMat {K : Type} [Field K] (m : ℕ) (c : K) : Matrix (Bits m) (Bits m) K :=
  Matrix.of fun x y => c ^ bitOverlap x y

/-- The external tensor price hypothesis. The field and price witnesses are
independent of the circuit or profile to be lower bounded. -/
def Geometry (p : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharP K p),
    ∀ m : ℕ, 64 ≤ m → ∀ c : K, c ≠ 0 → c ≠ 1 → ∃ P, PriceRules m (kernelMat m c) P

theorem rigid_nat {K : Type} [Field K] (l : ℕ) (hl : 64 ≤ l^2)
    {c : K} {P} (hp : PriceRules ((l^2 : ℕ) : ℝ) (kernelMat (l^2) c) P)
    (A : Matrix (Bits (l^2)) (Bits (l^2)) K)
    (he : 2^32 * supportCount (kernelMat (l^2) c - A) ≤ 2^(2*(l^2))) :
    2^l < A.rank := by
  have he' : supportCount (kernelMat (l^2) c - A) ≤ 2^(2*(l^2)-32) := by
    apply Nat.le_of_mul_le_mul_left (c:=2^32)
    · rwa [← pow_add, Nat.add_sub_of_le (show 32 ≤ 2*(l^2) by omega)]
    · positivity
  have hr : (1:ℝ) ≤ ((l^2:ℕ):ℝ) / 64 := by
    have h64 : (64:ℝ) ≤ ((l^2:ℕ):ℝ) := by exact_mod_cast hl
    linarith
  have h := price_rigidity hp (H:=1) le_rfl hr A
  have hcast : (2:ℝ)*((l^2:ℕ):ℝ) - 32 * 1 = ((2*(l^2)-32:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 32 ≤ 2*(l^2) by omega),Nat.cast_mul]; norm_num
  rw [hcast,Real.rpow_natCast,mul_one,Nat.cast_pow,Real.sqrt_sq (by positivity),
      Real.rpow_natCast] at h
  have hrank := h (by exact_mod_cast he')
  exact_mod_cast hrank
end PHCC
