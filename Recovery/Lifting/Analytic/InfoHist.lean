import Lifting.Analytic.InfoFinite
import Lifting.Analytic.InfoPowers

/-! Whole-word histograms are sufficient labels for product likelihoods. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped Classical BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ}

abbrev Hist (X : Type) (k : ℕ) := X → Fin (k+1)

def countWords (x : Fin k → X) : Hist X k := fun a =>
  ⟨#{i | x i = a}, Nat.lt_succ_of_le (by simpa using card_filter_le univ (fun i => x i = a))⟩

def weight (u : X → ℝ) (i : Hist X k) := ∏ a, (u a)^(i a).val

lemma weight_count (u : X → ℝ) (x : Fin k → X) :
    weight u (countWords x) = ∏ i, u (x i) := by
  rw [← prod_fiberwise univ x (fun i => u (x i))]
  refine prod_congr rfl fun a _ => ?_
  change (u a)^(#{i | x i = a}) = _
  rw [← prod_const]
  exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

def histLabel (k : ℕ) {u r : (Fin n → X) → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hr : ∀ x, 0 ≤ r x) :
    Label (copies k u) (copies k r) (Hist (Fin n → X) k) where
  tag x := countWords (blocks k n X x)
  val := weight u
  mass := weight r
  nn _ := prod_nonneg fun a _ => pow_nonneg (hu a) _
  mnn _ := prod_nonneg fun a _ => pow_nonneg (hr a) _
  onTag _ := weight_count _ _
  mTag _ := weight_count _ _

lemma hist_pair (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (k : ℕ) :
    log (Fintype.card (Hist X k × Hist Y k)) =
    ((Fintype.card X : ℝ) + Fintype.card Y) * log ((k:ℝ)+1) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,← pow_add]
  push_cast
  rw [Real.log_pow]
  push_cast
  rfl

variable [Nonempty X] [Nonempty Y] {G : Gadget X Y} {γ p : ℝ}

set_option maxHeartbeats 650000 in
lemma hist_bound (hg : 1 < γ) (hp : 1 < p) (hp2 : p ≤ 2) (hr : PositiveRecovery G γ p)
    (z : Word n) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (hz : 0 < profile G (fun x y => u x * v y) z)
    {c : Pattern n → ℝ}
    (ho : ∀ b, represents (profile G (fun x y => u x * v y)) b → price z c ≤ price z b)
    (k : ℕ) :
    let h := profile G (fun x y => u x * v y) z
    let D := (Fintype.card (Fin n → X) : ℝ) + Fintype.card (Fin n → Y)
    2 * log γ * ((k:ℝ) * h^(k-1) * price z c) ≤
      (k:ℝ) * h^(k-1) * internal G z (fun x y => u x * v y) +
        2 * (1 + D * log ((k:ℝ)+1)) * h^k := by
  let M := fun x y => u x * v y
  let M' := fun x y => copies k u x * copies k v y
  have hrx : ∀ x, 0 ≤ rowMass G z M x := fun x =>
    expect_nonneg fun y _ => mul_nonneg (mul_nonneg (hu x) (hv y))
      (prod_nonneg fun _ _ => G.dens_nonneg _ _ _)
  have hry : ∀ y, 0 ≤ colMass G z M y := fun y =>
    expect_nonneg fun x _ => mul_nonneg (mul_nonneg (hu x) (hv y))
      (prod_nonneg fun _ _ => G.dens_nonneg _ _ _)
  have hM : M' = fun x y => ∏ i : Fin k, M (blocks k n X x i) (blocks k n Y y i) := by
    funext x y
    simp [M', copies,M,prod_mul_distrib]
  have hr1 : rowMass G (repeatWord k z) M' = copies k (rowMass G z M) := by
    rw [hM]; exact funext (rowPower G z M k)
  have hr2 : colMass G (repeatWord k z) M' = copies k (colMass G z M) := by
    rw [hM]; exact funext (colPower G z M k)
  let A : Label (copies k u) (rowMass G (repeatWord k z) M') (Hist (Fin n → X) k) :=
    hr1.symm ▸ histLabel k hu hrx
  let B : Label (copies k v) (colMass G (repeatWord k z) M') (Hist (Fin n → Y) k) :=
    hr2.symm ▸ histLabel k hv hry
  obtain ⟨d,hd,hbound⟩ := finite_width A B hg hp hp2 hr
  rw [powers, hist_pair (Fin n → X) (Fin n → Y) k,block_profile] at hbound
  simp only [repeatWord,Equiv.apply_symm_apply,prod_const,card_univ,Fintype.card_fin] at hbound
  apply le_trans _ hbound
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (log_pos hg).le)
  rw [show profile G (fun x y => copies k u x * copies k v y) =
    fun w => ∏ i : Fin k, profile G M (blocks k n Bool w i) from
      funext (fun w => block_profile G w u v)] at hd
  exact min_block hz ho hd

end Pointwise
