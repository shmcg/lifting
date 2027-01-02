import Lifting.Quantum.Pull
noncomputable section
namespace Quantum
open Finset Matrix Balanced.Swap
open scoped MatrixOrder
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {n : ℕ} {J H : Type} [Fintype J] [Fintype H] [DecidableEq H]
def wt (w : Obs n) := ∏ i, star.output (w i)
def series (P : ℕ → Frame n J H) (t : ℝ) : Frame n J H :=
  fun w => poly (fun k => P k w) (n+1) t
structure Shape (P : ℕ → Frame n J H) (U : Sq H) (ν L : ℝ) : Prop where
  low : ∀ k i j, DegreeLT (k+1) (fun w => P k w i j)
  cap : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ w, gr (series P t w) ≤ U
  decay : ∀ k, k < n+1 → (∑ w, wt w • gr (P k w)) ≤ Real.exp (L-ν*k) • U

structure Reg (A : Table n H) (F : Frame n J H) (U : Sq H) (ν L e : ℝ) : Prop where
  fits : Fits A F
  approx : ∃ P : ℕ → Frame n J H, Shape P U ν L ∧
    ∀ w, gr (F w - series P 1 w) ≤ e • U

lemma catP (P : ℕ → Frame n J H) (w : Obs n) (t : ℝ) :
    series (fun k y => cat (P k y) 0) t w = cat (series P t w) 0 := by
  ext (i|i) j <;> simp [cat,series,poly,Matrix.sum_apply]
lemma catG (A : Matrix J H ℝ) : gr (cat A 0) = gr A := by unfold gr; rw [catGram]; simp

open SmoothLift SmoothLift.Switch SmoothLift.End SmoothLift.FinalDegree
attribute [local instance] Quantum.star
lemma unitReg {a b L η δ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hη : 0 < η) (hδ : 0 ≤ δ) (hc : LastCut n H a b L η δ)
    (A : Table n H) (hp : ∀ x, (A x).PosSemidef) (ht : ∀ x, A x ≤ 1) :
    ∃ (J : Type) (_ : Fintype J) (F : Frame n J H),
      Reg A F 1 (rate a b) L (3*η+2*δ*(1+η)) := by
  obtain ⟨J,_,V,hv,_,he⟩ := hc A hp ht
  obtain ⟨T,hT,hG,hE⟩ := shrink_op ha hab hη hδ A hp ht V hv he
  have hb0 := ha.trans hab
  let G := cut a b L T
  let U := Kmat 0 b (input A)
  let D := pull b G
  let P := fun k => pull b (band (FinalDegree.law b) G k)
  have target (w : Obs n) : mixG b U w = avg A w := by
    change mixG b U w = ∑ x : Fin n → X, (∏ i, star.posterior (w i) (x i)) • A x
    rw [← initial,← tower_Kmat 0 b 1 hb0]
    simp only [Kmat,div_one,embed,kernelAll,mixG,U]
  have lo (w : Obs n) : gr (D w) ≤ avg A w := by
    rw [← target,show gr (D w) = _ from pullG hb0 hb G w]
    exact mixBound hb0 hb hG w
  let Δ := fun w : Obs n => avg A w - gr (D w)
  choose B hB using fun w => residual (Δ w) (sub_nonneg.mpr (lo w))
  have eq (w : Obs n) : series P 1 w = D w := by
    unfold series P
    rw [pullP]
    simp_rw [band_one (FinalDegree.law b) (law_one b)]
    rfl
  refine ⟨_,inferInstance,fun w => cat (D w) (B w),fun w => ?_,
    fun k w => cat (P k w) 0,⟨?_,?_,?_⟩,?_⟩
  · rw [catGram,hB]; unfold Δ gr; abel
  · rintro k (i|i) j
    · exact .smul _ ((Hoeffding.level_degree (FinalDegree.law b) k (fun x => G x i.2 j)).comp
        (fun u y => i.1 u y))
    · exact .zero
  · intro t h0 h1 w
    rw [catP,catG,series]
    unfold P
    rw [pullP,pullG hb0 hb,← mixC b (1 : Sq H) w]
    apply mixBound hb0 hb
    exact fun x => band_bound _ (law_nn hb0.le hb) (law_one b) G 1 zero_le_one
      (fun y => (hG y).trans (target_bound b hb0 A ht y)) x h0 h1
  · intro k hk
    simp only [catG,P,pullG hb0 hb]
    rw [show ∀ F : W n → Sq H, (∑ w, wt w • mixG b F w) = _ from mixSum b]
    exact cutBands ha hab hb T hT k hk
  · intro w
    rw [catP,eq,show cat (D w) (B w) - cat (D w) 0 = cat 0 (B w) by
      ext (i|i) j <;> simp [cat],gr,catGram,hB,conjTranspose_zero,Matrix.zero_mul,zero_add]
    unfold Δ D
    rw [pullG hb0 hb,← target,← mixC b ((3*η+2*δ*(1+η)) • (1 : Sq H)) w]
    have h := mixBound hb0 hb hE w
    simp only [mixG,Pi.sub_apply,smul_sub,sum_sub_distrib] at h
    exact h
end Quantum
