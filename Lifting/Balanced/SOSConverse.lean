module

public import Lifting.Balanced.SOS
public import Lifting.Balanced.SignedParity

@[expose] public section

/-! Exponential Fourier error in SOS recovery forces non-factorability. -/
open Finset Matrix
open scoped BigOperators MatrixOrder
noncomputable section
namespace Balanced
namespace Swap
variable {n d e : ℕ} {f g : Word n → ℝ}

lemma DegreeLT.top (hf : DegreeLT d f) (hn : d ≤ n) : fourier f univ = 0 := by
  induction hf with
  | zero => simp [fourier]
  | depends s hs f hf =>
    obtain ⟨i,hi⟩ : ∃ i : Fin n, i ∉ s := by
      by_contra! he
      have hu : s = univ := eq_univ_of_forall he
      simp [hu] at hs
      omega
    let t : Word n := fun j => if j = i then true else false
    have h : (fun z => f (shift z t)) = f := by
      funext z
      refine hf _ _ fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [shift, t, hji]
    have ht : chi univ t = -1 := by
      unfold chi
      rw [prod_eq_single_of_mem i (mem_univ _)]
      · simp [t,sgn]
      · intro j _ hj; simp [t,hj,sgn]
    have u := fourier_shift f univ t
    rw [h,ht] at u
    linarith
  | add _ _ ih ig =>
    simp only [fourier,add_mul,expect_add_distrib] at *
    rw [ih,ig,add_zero]
  | smul a _ ih =>
    simp only [fourier,mul_assoc,← mul_expect] at *
    rw [ih,mul_zero]

lemma DegreeLT.mul (hf : DegreeLT d f) (hg : DegreeLT e g) :
    DegreeLT (d+e) (fun z => f z * g z) := by
  induction hf with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ ih ik => simp only [add_mul]; exact .add ih ik
  | smul a _ ih => simp only [mul_assoc]; exact .smul a ih
  | depends s hs f hf =>
    induction hg with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ ih ik => simp only [mul_add]; exact .add ih ik
    | smul a _ ih => simp only [mul_left_comm (f _) a]; exact .smul a ih
    | depends t ht g hg =>
      refine .depends (s ∪ t) ((card_union_le s t).trans_lt (Nat.add_lt_add hs ht)) _ ?_
      intro x y h
      rw [hf x y (fun i hi => h i (mem_union_left _ hi)),
          hg x y (fun i hi => h i (mem_union_right _ hi))]

theorem SOS.top (h : SOS d f) (hn : d + d ≤ n) : fourier f univ = 0 := by
  induction h with
  | zero => simp [fourier]
  | square hf => simp only [sq]; exact (hf.mul hf).top hn
  | add _ _ ih ig =>
    simp only [fourier,add_mul,expect_add_distrib] at *
    rw [ih,ig,add_zero]
  | scale ha _ ih =>
    simp only [fourier,mul_assoc,← mul_expect] at *
    rw [ih,mul_zero]

end Swap

variable {X Y : Type} [Fintype X] [Fintype Y]
open Swap
/-- The approximating sum of squares may depend on the cutoff d. -/
def SOSRecovery (G : Gadget X Y) (C c : ℝ) : Prop :=
  ∀ {n r d : ℕ} (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
    {L : ℝ}, (∀ x, (A x).PosSemidef) → (∀ y, (B y).PosSemidef) →
    (∀ x y, (A x * B y).trace ≤ L) → 0 ≤ L →
    ∃ q, SOS d q ∧
      (∑ s, |fourier (fun z => profile G (fun x y => (A x * B y).trace) z - q z) s|) ≤
      C * Real.exp (-c * d) * (r * L)
end Balanced
namespace Balanced
open Swap
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem SOSRecovery.rank {G : Gadget X Y} {C c : ℝ} (hrec : SOSRecovery G C c)
    (hc : 0 < c) : 2 ≤ (Matrix.of G.g).rank := by
  apply (not_factorable_iff_rank G).mp
  intro hf
  obtain ⟨m,hm⟩ := exists_nat_gt (4*C/c)
  let d := m+1
  have hsmall : C * Real.exp (-c * (d : ℝ)) < 1/4 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    have h := (div_lt_iff₀ hc).mp hm
    have hd : (d : ℝ) = (m : ℝ)+1 := by simp [d]
    nlinarith [Real.add_one_le_exp (c * (d : ℝ))]
  obtain ⟨u,v,hu,hv,_,_,_,hpar⟩ := parity_rectangle G hf (n := d+d) (by unfold d; omega)
  let M : ℝ → Mat (Fin 1) := fun a => a • 1
  have pos (a : ℝ) (h : a = 0 ∨ a = 1) : (M a).PosSemidef := by
    rcases h with rfl|rfl <;> simp [M, Matrix.PosSemidef.zero, Matrix.PosSemidef.one]
  have tr (a b : ℝ) : (M a * M b).trace = a*b := by
    simp [M, mul_comm]
  have hb (x y) : (M (u x) * M (v y)).trace ≤ 1 := by
    rw [tr]
    rcases hu x with h|h <;> rcases hv y with k|k <;> norm_num [h,k]
  obtain ⟨q,hq,herr⟩ := hrec (d := d) (fun x => M (u x)) (fun y => M (v y))
    (fun x => pos _ (hu x)) (fun y => pos _ (hv y)) hb zero_le_one
  simp only [tr, Nat.cast_one, mul_one] at herr
  have ht := (single_le_sum (f := fun s =>
    |fourier (fun z => profile G (fun x y => u x * v y) z - q z) s|)
      (fun _ _ => abs_nonneg _) (mem_univ univ)).trans herr
  have hzero := hq.top le_rfl
  simp only [fourier, sub_mul, expect_sub_distrib] at hpar hzero ht
  rw [hpar,hzero,sub_zero,abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at ht
  exact hsmall.not_ge ht
end Balanced
