import Lifting.Quantum.Envelope
noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap
open scoped MatrixOrder BigOperators
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {n : ℕ} {I J R M : Type} [Fintype I] [Fintype J] [Fintype R] [DecidableEq R]
  [Fintype M] [DecidableEq M] {ν L e : ℝ} {A : Table n R} {U V X Y : Sq R}

lemma dc (U V : Sq R) : dot U V = dot V U := by simp [dot,mul_comm]
lemma ds (t : ℝ) (U V : Sq R) : dot (t • U) V = t * dot U V := by
  simp [dot,mul_assoc,Finset.mul_sum]
lemma dnn (hu : 0 ≤ U) (hv : 0 ≤ V) : 0 ≤ dot U V := by
  obtain ⟨F,rfl⟩ := residual U hu
  obtain ⟨G,rfl⟩ := residual V hv
  rw [← dotWave]
  exact sum_nonneg fun _ _ => mul_self_nonneg _
lemma dm (hu : U ≤ X) (hv : 0 ≤ V) : dot U V ≤ dot X V := by
  have h := dnn (sub_nonneg.mpr hu) hv
  simpa only [dot,Matrix.sub_apply,sub_mul,sum_sub_distrib,sub_nonneg] using h
lemma dd (U V : Sq R) (M : Type) [Fintype M] [DecidableEq M] :
    dot (dup M U) (dup M V) = Fintype.card M * dot U V := by
  simp only [dot,dup,Matrix.of_apply,Fintype.sum_prod_type,ite_mul,mul_ite,mul_zero,
    zero_mul,ite_true,sum_ite_eq,mem_univ,sum_const,card_univ,nsmul_eq_mul,Finset.mul_sum]
lemma dMean (G : Obs n → Sq R) (U : Sq R) :
    (𝔼 w, dot (G w) U) = dot (∑ w, wt w • G w) U := by
  rw [← uniform]
  change (∑ w, wt w * dot (G w) U) = _
  simp only [dot,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,
    mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm
lemma value (F : Frame n I R) (G : Frame n J R) (z : Word n) :
    ip (pack (wave F G z)) (pack (wave F G z)) =
    𝔼 w, dot (gr (F w)) (gr (G (turn z w))) := by
  rw [pack_ip]
  exact expect_congr rfl fun w _ => dotWave _ _ _
lemma sideL {F : Frame n I R} {G : Frame n J R}
    (hf : (∑ w, wt w • gr (F w)) ≤ U) (hg : ∀ w, gr (G w) ≤ V)
    (hv : 0 ≤ V) (z : Word n) :
    ip (pack (wave F G z)) (pack (wave F G z)) ≤ dot U V := by
  rw [value]
  refine le_trans (b:=𝔼 w, dot (gr (F w)) V) (expect_le_expect fun w _ => ?_) ?_
  · rw [dc,dc _ V]; exact dm (hg _) (gps _)
  · rw [dMean]; exact dm hf hv
lemma sideR {F : Frame n I R} {G : Frame n J R}
    (hf : ∀ w, gr (F w) ≤ U) (hg : (∑ w, wt w • gr (G w)) ≤ V)
    (hu : 0 ≤ U) (z : Word n) :
    ip (pack (wave F G z)) (pack (wave F G z)) ≤ dot V U := by
  rw [value]
  refine le_trans (b:=𝔼 w, dot (gr (G (turn z w))) U)
    (expect_le_expect fun w _ => ?_) ?_
  · rw [dc _ U]; exact dm (hf _) (gps _)
  · rw [turn_avg z (fun w => dot (gr (G w)) U),dMean]; exact dm hg hu
lemma regCap {F : Frame n I R} (hf : Fits A F) (ha : ∀ x, A x ≤ U) (w) :
    gr (F w) ≤ U := by
  rw [gr,hf,avg]
  apply (sum_le_sum (g:=fun x => dist w x • U) fun x _ =>
    SmoothLift.Projection.mono_smul_psd (ha x) (dist_nn w x)).trans
  rw [← Finset.sum_smul,dist_sum,one_smul]
lemma both {F : Frame n I R} {G : Frame n J R}
    (hf : ∀ w, gr (F w) ≤ U) (hg : ∀ w, gr (G w) ≤ V) (hu : 0 ≤ U) (z : Word n) :
    ip (pack (wave F G z)) (pack (wave F G z)) ≤ dot U V := by
  rw [value,← Fintype.expect_const (ι:=Obs n) (dot U V)]
  refine expect_le_expect fun w _ => (dm (hf _) (gps _)).trans ?_
  rw [dc,dc U V]
  exact dm (hg _) hu
end Quantum
