module

public import Lifting.Balanced.SOSScale
public import Lifting.Balanced.SOSCut
public import Lifting.Balanced.SOSGoal
public import Lifting.Balanced.Interp

@[expose] public section

/-!
# Finite-channel Gram smoothing in mean-square Frobenius norm

The law and the endpoint are equalities of finite sums. The constants
depend on the contraction through the tilt of the final time interval.
-/

noncomputable section
open Finset Matrix
open scoped MatrixOrder
namespace SmoothLift
set_option linter.concreteInstances false
variable [sys : System]
open Switch FinalDegree
namespace End
variable {n : ℕ} {r : Type}

lemma earlier_law (b : ℝ) (z : I) :
    ∑ y, sys.output y * kernel b y z = law b z := by
  have h := tower b 1 (by norm_num) (fun w => if w=z then (1:ℝ) else 0)
  have one (f : I → ℝ) : Unconditional.avg (law 1) f =
      ∑ y, sys.output y * f (.inr y) := by
    rw [Unconditional.avg, Fintype.sum_sum_type]
    simp [law, Unconditional.uniform]
  rw [one, div_one] at h
  simp only [← kernel_eval, Unconditional.avg, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true] at h
  exact h

def embed (y : Fin n → Y) : W n := fun i => .inr (y i)

lemma initial (A : (Fin n → X) → Mat r) (w : Fin n → Y) :
    Kmat 0 1 (input A) (embed w) =
      ∑ x : Fin n → X, (∏ i, sys.posterior (w i) (x i)) • A x := by
  ext u v
  have h := Projection.independent_draw (fun i => sys.posterior (w i))
    (fun _ => Sum.inl) (fun z => input A z u v)
  have hs (y : Y) (z : I) : (∑ x : X, if Sum.inl x = z then sys.posterior y x else 0)
      = kernel 0 y z := by
    cases z <;> simp [kernel]
  simp_rw [hs] at h
  simp only [Kmat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, zero_div,
    embed, kernelAll]
  exact h.symm

lemma transport [Fintype r] {J : Type} [Fintype J] {b E : ℝ} {d : ℕ}
    (hb : 0 < b) (hb' : b ≤ 1)
    (A : (Fin n → X) → Mat r) (L : W n → Matrix J r ℝ)
    (hL : ∀ i j, Balanced.Swap.DegreeLT d (fun w => L w i j))
    (he : (∑ w, Reconstruct.μ b w *
      Balanced.Swap.frobSq (Kmat 0 b (input A) w - (L w)ᴴ * L w)) ≤ E) :
    ∃ (J' : Type) (_ : Fintype J') (H : (Fin n → Y) → Matrix J' r ℝ),
      (∀ i j, Balanced.Swap.DegreeLT d (fun w => H w i j)) ∧
      (∑ w : Fin n → Y, (∏ i, sys.output (w i)) *
        Balanced.Swap.frobSq ((∑ x : Fin n → X, (∏ i, sys.posterior (w i) (x i)) • A x)
          - (H w)ᴴ * H w)) ≤ E := by
  have hk (y : Y) (z : I) : 0 ≤ kernel b y z := by
    cases z with
    | inl x => exact mul_nonneg (sub_nonneg.mpr hb') (sys.knn _ _)
    | inr y => simp only [kernel]; split <;> positivity
  have htarget (y : Fin n → Y) :
      (∑ z : W n, (∏ i, kernel b (y i) (z i)) • Kmat 0 b (input A) z) =
      ∑ x : Fin n → X, (∏ i, sys.posterior (y i) (x i)) • A x := by
    rw [← initial, ← tower_Kmat 0 b 1 hb]
    simp only [Kmat, div_one, embed, kernelAll]
  obtain ⟨H,hH,h⟩ := Balanced.Swap.transport_kernel (I:=Fin n)
    (fun _ => kernel b) (fun _ => hk) (fun _ => kernel_one b)
    (fun _ => sys.output) (fun _ => sys.onn) (Kmat 0 b (input A)) L hL
  refine ⟨_,inferInstance,H,hH,?_⟩
  simp_rw [htarget, earlier_law] at h
  exact h.trans he

end End


open Corrected

omit sys in
/-- Uniform in alphabets, arity and matrix dimension. Only the one-letter
centered contraction parameter determines the constants. -/
theorem smoothing_uniform {ρ : ℝ} (hρ : ρ < 1) :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ s : System, s.ρ = ρ → @Estimate s K k := by
  have hν : 0 < Local.degreeTilt 0 (1/32) ρ := by
    have h : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    exact Real.log_pos (lt_add_of_pos_right _ (mul_pos (mul_pos h (sub_pos.mpr hρ))
      (by norm_num)))
  obtain ⟨C,c,hC,hc,hfour⟩ := Balanced.Swap.fourth _ hν
  obtain ⟨K,k,hK,hk,hscale⟩ := choose_scale hC hc
  refine ⟨K,k,hK,hk,?_⟩
  intro s hs n r d A hp ht
  let _ : System := s
  obtain ⟨m,hL,hE⟩ := hscale d
  have hν' : rate (time m m) (time m (m+1)) = Local.degreeTilt 0 (1/32) ρ := by
    simp only [rate, Local.degreeTilt, last_length, sub_zero]
    rw [← hs]
  have hh : Balanced.Swap.Fourth (rate (time m m) (time m (m+1))) C c := by
    rw [hν']
    exact hfour
  have hb : time m (m+1) ≤ 1 := by linarith [time_hi m]
  obtain ⟨J,_,L,hdeg,he⟩ := Balanced.Swap.cut_error
    (time_pos m m) (time_strict m m) hb hL (η_pos m)
    (Scales.delta_bounds (m+1)).1.le (last_cut m n (Fin r)) hh A hp ht d
  exact End.transport (time_pos m (m+1)) hb A L hdeg (he.trans hE)

/-- Every contracting finite channel has exponential Gram smoothing. -/
theorem smoothing : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Estimate C c := by
  obtain ⟨C,c,hC,hc,h⟩ := smoothing_uniform sys.lt
  exact ⟨C,c,hC,hc,h sys rfl⟩

end SmoothLift
