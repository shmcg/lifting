import Lifting.Quantum.Scale
noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap Real
open scoped MatrixOrder BigOperators
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {n r q d p s l : ℕ} {J R Z : Type} [Fintype J] [Fintype R] [DecidableEq R]
  [Fintype Z] {δ L e E u D : ℝ} {U V : Sq R}

theorem Play.interactive {A B : Table n R} {P : Answers n Z} (h : Play n Z A B r q P)
    (hδ : 0 < δ) (he : 0 ≤ e) (hu : 0 ≤ u) (hD : 0 ≤ D)
    (bank' : Bank n (16*δ) L e) (hc : 8*e + 2*tailCost δ L d ≤ u)
    (hU : U.PosDef) (hV : V.PosDef) (hd : dot U V * ((2:ℝ)^q)^2 ≤ D)
    (ha : ∀ x, A x ≤ U) (hb : ∀ x, B x ≤ V)
    {G : Frame n J R} (hg : Reg B G V (16*δ) L e) (hx : AtCut p E A G) :
    Prepared (p+r*(d+d)) (law P) (2^r*(E+8*(u*D))) := by
  classical
  induction h generalizing J p E with
  | stop C hp hc' =>
    rw [zero_mul,add_zero,pow_zero,one_mul]
    exact (finish hx hg.fits C hp hc').mono (le_add_of_nonneg_right (by positivity))
  | @send R _ A B b r q hb' T hp hs P rest ih =>
    let M := Fin (2^b)
    let X := (Fintype.card M : ℝ) • dup M U
    let Y := dup M V
    have hm : 0 < (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos
    have hX : X.PosDef := (dupPD hU).smul hm
    have hY : Y.PosDef := dupPD hV
    have hT : ∀ x, T x ≤ X := sendDom hs hp hU ha
    have hB : ∀ x, carry M B x ≤ Y := fun x => dupMono (hb x)
    have hXY : dot X Y * ((2:ℝ)^q)^2 ≤ D := by
      unfold X Y
      rw [ds,dd]
      simp only [M,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      rw [pow_add] at hd
      apply le_trans _ hd
      exact le_of_eq (by ring)
    have hnn := dnn hX.posSemidef.nonneg hY.posSemidef.nonneg
    have hc' : (8*e + 2*tailCost δ L d) * dot X Y ≤ u*D := by
      have hle := (le_mul_of_one_le_right hnn
        (one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=q)) (n:=2))).trans hXY
      exact mul_le_mul hc hle hnn hu
    obtain ⟨I,_,F,hf⟩ := bank' _ T X hX hp hT
    obtain ⟨K,_,v,hv,hv'⟩ := hx
    have h : Near p (fun z => pack (wave F (receive M G) z)) E := by
      apply hv.free
      intro z t
      rw [hv',wave_ip hf.fits]
      exact (hs.transfer G z t).symm
    have hy := regDup (M:=M) hg
    have hz := relayOp hδ hX.posSemidef.nonneg hY.posSemidef.nonneg he hf hy hB hc' h
    have hn : AtCut (p+(d+d)) (2*E+2*(4*(u*D))) (carry M B) F :=
      ⟨_,inferInstance,_,hz,wave_ip hy.fits F⟩
    have hh := ih hY hX (by rw [dc]; exact hXY) hB hT hf hn
    rw [law_trans,show p+(r+1)*(d+d)=p+(d+d)+r*(d+d) by ring,
      show (2:ℝ)^(r+1)*(E+8*(u*D))=2^r*(2*E+2*(4*(u*D))+8*(u*D)) by ring]
    exact hh

lemma Protocol.strong {P : Answers n Z} (h : Protocol s r q P)
    (hδ : 0 < δ) (hl : 0 ≤ L) (he : 0 ≤ e) (hu : 0 ≤ u)
    (hbank : Bank n (16*δ) L e) (hc : 8*e + 2*tailCost δ L d ≤ u) :
    Prepared (r*(d+d)) (law P) (2^r*(8*(u*(2*((2:ℝ)^q)^2)))) := by
  obtain ⟨R,_,_,_,ρ,_,hp,ht,play⟩ := h
  let t := (Fintype.card R : ℝ)⁻¹
  have ht' : 0 < t := by unfold t; positivity
  let U := ρ + t • (1 : Sq R)
  have hU : U.PosDef := Matrix.PosDef.posSemidef_add hp (Matrix.PosDef.one.smul ht')
  have hv : dot U 1 = 2 := by
    have hd : dot U 1 = U.trace := by simp [dot,Matrix.one_apply,Matrix.trace]
    rw [hd,show U = _ from rfl,trace_add,ht,trace_smul,trace_one,smul_eq_mul,
      inv_mul_cancel₀ (by positivity)]; norm_num
  have ha : ρ ≤ U := le_add_of_nonneg_right (ps zero_le_one ht'.le)
  have hres := play.interactive hδ he hu (D:=2*((2:ℝ)^q)^2) (by positivity)
    hbank hc hU Matrix.PosDef.one (by rw [hv]) (fun _ => ha) (fun _ => le_rfl)
    (initReg _ hl he) (start ρ ht)
  simpa only [zero_add] using hres
end Quantum
