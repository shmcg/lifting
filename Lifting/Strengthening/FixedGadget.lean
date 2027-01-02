import Lifting.Arbitrary.Graph
import Lifting.Balanced.Channel
import Lifting.Balanced.Signed
import Lifting.Balanced.SOSBasic

/-!
The rare-flip gadget and the exact profile of a repeated XOR matrix.
Addresses have cardinality m+2 so that two different addresses always exist.
Bool true denotes a minus sign.
-/
noncomputable section
namespace Arbitrary.Fixed
open Finset
open scoped BigOperators
open Balanced (Word)
open Balanced.Swap (shift)

abbrev Addr (m : ℕ) := Fin (m+2)
abbrev Letter (m : ℕ) := Addr m × Bool
abbrev Addresses (m n : ℕ) := Fin n → Addr m
variable {m n : ℕ}

def hit (i j : Addr m) : Bool := decide (i = 0 ∧ j = 0)

def miss (m : ℕ) : Addr m := ⟨1, by omega⟩

@[simp] lemma miss_ne_zero (m : ℕ) : miss m ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [miss] at this

def rare (m : ℕ) : Gadget (Letter m) (Letter m) where
  g x y := (x.2 ^^ y.2) ^^ hit x.1 y.1
  onto b := ⟨(miss m, false), (0, b), by simp [hit]⟩

lemma row_inner (s a : Bool) (i j : Addr m) :
    (𝔼 b : Bool, (rare m).edge s (i,a) (j,b)) = 1/2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  cases s <;> cases a <;> cases h : hit i j <;>
    norm_num [Gadget.edge, rare, h]

lemma col_inner (s b : Bool) (i j : Addr m) :
    (𝔼 a : Bool, (rare m).edge s (i,a) (j,b)) = 1/2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  cases s <;> cases b <;> cases h : hit i j <;>
    norm_num [Gadget.edge, rare, h]

lemma row_edge (s : Bool) (x : Letter m) :
    (𝔼 y, (rare m).edge s x y) = 1/2 := by
  rcases x with ⟨i,a⟩
  rw [Balanced.eprod]
  simp only [row_inner, Fintype.expect_const]

lemma freq_rare (s : Bool) :
    (rare m).freq s = 1/2 := by
  simp only [Gadget.freq, row_edge, Fintype.expect_const]

lemma regular_rare (m : ℕ) : Regular (rare m) where
  row s x := by
    simp only [Gadget.dens, ← expect_div, row_edge, freq_rare]
    norm_num
  col s y := by
    rcases y with ⟨j,b⟩
    simp only [Gadget.dens, ← expect_div, freq_rare]
    rw [Balanced.eprod]
    simp only [col_inner, Fintype.expect_const]
    norm_num

lemma connected_rare (m : ℕ) (s : Bool) : Connected (rare m) s := by
  intro u v he x y
  have h₁ (i : Addr m) (a : Bool) : u (i,a) = v (miss m,a ^^ s) :=
    he _ _ (by cases s <;> cases a <;> simp [rare, hit])
  have h₂ (j : Addr m) (b : Bool) : u (miss m,b ^^ s) = v (j,b) :=
    he _ _ (by cases s <;> cases b <;> simp [rare, hit])
  have flip : u (0,false) = v (0,!s) :=
    he _ _ (by cases s <;> simp [rare,hit])
  have join : u (miss m,false) = u (miss m,true) := by
    calc
      _ = v (miss m,false ^^ s) := h₁ _ _
      _ = u (0,false) := (h₁ _ _).symm
      _ = v (0,!s) := flip
      _ = u (miss m, (!s) ^^ s) := (h₂ _ _).symm
      _ = _ := by cases s <;> rfl
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  rw [h₁, ← h₂ j b, ← h₁ (miss m) a]
  cases a <;> cases h : b ^^ s <;> first | rfl | exact join | exact join.symm

lemma rare_graph (m : ℕ) : Combinatorial (rare m) :=
  (good_iff_combinatorial _).mp ⟨regular_rare m, connected_rare m⟩

def bits (x : Fin n → Letter m) : Word n := fun k => (x k).2
def mask (i j : Addresses m n) : Word n := fun k => hit (i k) (j k)

/-- Independent flips, realized by a single distinguished pair of addresses. -/
def noise (m : ℕ) (f : Word n → ℝ) (z : Word n) : ℝ :=
  𝔼 i : Addresses m n, 𝔼 j : Addresses m n, f (shift z (mask i j))

def repeatXor (m : ℕ) (f : Word n → ℝ)
    (x y : Fin n → Letter m) : ℝ := f (shift (bits x) (bits y))

private def zip (i : Addresses m n) (x : Word n) : Fin n → Letter m :=
  fun k => (i k, x k)

private def zipEquiv (m n : ℕ) : Addresses m n × Word n ≃ (Fin n → Letter m) where
  toFun t := zip t.1 t.2
  invFun w := (fun k => (w k).1, bits w)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma split_mean (F : (Fin n → Letter m) → ℝ) :
    (𝔼 w, F w) = 𝔼 i, 𝔼 x, F (zip i x) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (zipEquiv m n) _ _ (fun _ => rfl)).symm

private lemma dens_sum (s a : Bool) (i j : Addr m) :
    (𝔼 b : Bool, (rare m).dens s (i,a) (j,b)) = 1 := by
  simp only [Gadget.dens, ← expect_div, row_inner, freq_rare]
  norm_num

private lemma row_profile (f : Word n → ℝ) (z : Word n)
    (i j : Addresses m n) (x : Word n) :
    (𝔼 b : Word n, f (shift x b) *
      ∏ k, (rare m).dens (z k) (i k,x k) (j k,b k)) = f (shift z (mask i j)) := by
  have hw (b : Word n) :
      f (shift x b) * (∏ k, (rare m).dens (z k) (i k,x k) (j k,b k)) =
      f (shift z (mask i j)) * (∏ k, (rare m).dens (z k) (i k,x k) (j k,b k)) := by
    by_cases h : ∀ k, (rare m).g (i k,x k) (j k,b k) = z k
    · have hx : shift x b = shift z (mask i j) := by
        funext k
        simp only [shift, mask, ← h k, rare]
        cases x k <;> cases b k <;> cases hit (i k) (j k) <;> rfl
      rw [hx]
    · obtain ⟨k,hk⟩ := not_forall.mp h
      have hzero : (rare m).dens (z k) (i k,x k) (j k,b k) = 0 := by
        simp [Gadget.dens,Gadget.edge,hk]
      rw [prod_eq_zero (mem_univ k) hzero, mul_zero, mul_zero]
  simp_rw [hw]
  rw [← mul_expect, Balanced.Signed.tensorMean
    (fun k a => (rare m).dens (z k) (i k,x k) (j k,a))]
  simp only [dens_sum, prod_const_one, mul_one]

theorem profile_repeat (m : ℕ) (f : Word n → ℝ) :
    profile (rare m) (repeatXor m f) = noise m f := by
  funext z
  unfold profile noise
  rw [split_mean]
  refine expect_congr rfl fun i _ => ?_
  calc
    _ = 𝔼 _x : Word n, 𝔼 j : Addresses m n, f (shift z (mask i j)) := by
      refine expect_congr rfl fun x _ => ?_
      rw [split_mean]
      exact expect_congr rfl fun j _ => row_profile f z i j x
    _ = _ := Fintype.expect_const _


private lemma coordinate {α : Type} [Fintype α] [Nonempty α] (k : Fin n) (g : α → ℝ) :
    (𝔼 x : Fin n → α, g (x k)) = 𝔼 a, g a := by
  let h : Fin n → α → ℝ := fun l a => if l = k then g a else 1
  have hx (x : Fin n → α) : (∏ l, h l (x l)) = g (x k) := by
    rw [prod_eq_single_of_mem k (mem_univ _)]
    · simp [h]
    · intro l _ hl; simp [h, hl]
  have hs := Balanced.Signed.tensorMean h
  simp only [hx] at hs
  rw [hs, prod_eq_single_of_mem k (mem_univ _)]
  · simp [h]
  · intro l _ hl; simp [h, hl]

def flipMass (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)^2

lemma hit_probability (m : ℕ) (k : Fin n) :
    (𝔼 i : Addresses m n, 𝔼 j : Addresses m n,
      if mask i j k then (1 : ℝ) else 0) = flipMass m := by
  unfold mask
  have h (i : Addresses m n) := coordinate k (fun b : Addr m => if hit (i k) b then (1 : ℝ) else 0)
  simp_rw [h]
  rw [coordinate k (fun a : Addr m => 𝔼 b : Addr m, if hit a b then (1 : ℝ) else 0)]
  have hd (a b : Addr m) :
      (if hit a b then (1 : ℝ) else 0) = if a = 0 then (if b = 0 then 1 else 0) else 0 := by
    by_cases ha : a = 0 <;> simp [hit,ha]
  simp_rw [hd]
  simp only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  simp [Addr, flipMass, ← inv_pow]
  ring

end Arbitrary.Fixed
