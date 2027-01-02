import Lifting.Quantum.Test
noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap Balanced.Interp
open scoped MatrixOrder BigOperators
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {n d q : ℕ} {I J R : Type} [Fintype I] [Fintype J] [Fintype R] [DecidableEq R]
  {δ L e E b : ℝ} {U V : Sq R} {A B : Table n R} {F : Frame n I R} {G : Frame n J R}
  {P : ℕ → Frame n I R} {Q : ℕ → Frame n J R}

lemma loosen {f : Word n → ℝ} {k : ℕ} (h : DegreeLT k f) (hk : k ≤ d) :
    DegreeLT d f := by
  induction h with
  | zero => exact .zero
  | depends s hs f hf => exact .depends _ (hs.trans_le hk) _ hf
  | add _ _ i j => exact .add i j
  | smul t _ i => exact .smul t i

lemma approxLow (hp : Shape P U (16*δ) L) (hq : Shape Q V (16*δ) L)
    (z : Word n) (w : Obs n) (p : I × J) :
    DegreeLT (d+d) (fun t => approxWave P Q δ d z (act t w) p) := by
  let f (i j : ℕ) (t : Word n) := wave (P i) (Q j) z (act t w) p * coeff δ d (i+j)
  refine sum_closed _ .zero (fun _ _ => DegreeLT.add) (range (n+1))
    (fun i t => ∑ j ∈ range (n+1), f i j t) fun i =>
      sum_closed _ .zero (fun _ _ => DegreeLT.add) _ (f i) fun j => ?_
  by_cases h : d ≤ i+j
  · simp only [f,coeff_zero δ h,mul_zero]; exact .zero
  simp only [f,mul_comm _ (coeff δ d (i+j))]
  apply DegreeLT.smul
  apply loosen (k:=i+1+(j+1)) _ (by omega)
  simp only [wave,pair,Matrix.mul_apply,conjTranspose_apply,star_trivial]
  refine sum_closed _ .zero (fun _ _ => DegreeLT.add) univ
    (fun a t => P i (act t w) p.1 a * Q j (turn z (act t w)) p.2 a) ?_
  intro a
  exact prodLow ((hp.low i p.1 a).comp (fun u c => ((w u).1,(w u).2.1,(w u).2.2 ^^ c)))
    ((hq.low j p.2 a).comp (fun u c => flip (z u) ((w u).1,(w u).2.1,(w u).2.2 ^^ c)))

lemma diffIp (x y : Vec I) : err x y = ip (x-y) (x-y) := by simp [ip,err,pow_two]
lemma errL (F H : Frame n I R) (G : Frame n J R) (z : Word n) :
    err (pack (wave F G z)) (pack (wave H G z)) =
    ip (pack (wave (F-H) G z)) (pack (wave (F-H) G z)) := by
  rw [diffIp,show pack (wave F G z) - pack (wave H G z) = pack (wave (F-H) G z) by
    ext; simp [pack,wave,pair,Matrix.sub_mul,mul_sub]]
lemma errR (F : Frame n I R) (G K : Frame n J R) (z : Word n) :
    err (pack (wave F G z)) (pack (wave F K z)) =
    ip (pack (wave F (G-K) z)) (pack (wave F (G-K) z)) := by
  rw [diffIp,show pack (wave F G z) - pack (wave F K z) = pack (wave F (G-K) z) by
    ext; simp [pack,wave,pair,Matrix.mul_sub,mul_sub]]

theorem relayOp (hδ : 0 < δ) (hu : 0 ≤ U) (hv : 0 ≤ V) (he : 0 ≤ e)
    (hf : Reg A F U (16*δ) L e) (hg : Reg B G V (16*δ) L e)
    (hb : ∀ x, B x ≤ V)
    (hc : (8*e + 2*tailCost δ L d) * dot U V ≤ b)
    (hx : Near q (fun z => pack (wave F G z)) E) :
    Near (q+(d+d)) (fun z => pack (wave G F z)) (2*E+2*(4*b)) := by
  obtain ⟨P,hp,hr⟩ := hf.approx
  obtain ⟨Q,hq,hs⟩ := hg.approx
  have hx' (z : Word n) : err (pack (wave F G z)) (pack (approxWave P Q δ d z)) ≤ b := by
    have h1 := both (F:=F-series P 1) (G:=G) hr (regCap hg.fits hb) (ps hu he) z
    have h2 := both (F:=series P 1) (G:=G-series Q 1) (hp.cap 1 zero_le_one le_rfl) hs hu z
    rw [← errL,ds] at h1
    rw [← errR,dc,ds,dc V U] at h2
    have h3 := tri (pack (wave F G z)) (pack (wave (series P 1) G z))
      (pack (wave (series P 1) (series Q 1) z))
    apply (tri _ (pack (wave (series P 1) (series Q 1) z)) _).trans
    linarith only [h1,h2,h3,hc,waveCost hδ hu hv hp hq z d]
  apply (translate (l:=approxWave P Q δ d) hx (approxLow hp hq) hx').free
  intro z t
  rw [pack_ip,pack_ip]
  refine expect_congr rfl fun w _ => Fintype.sum_equiv (Equiv.prodComm I J) _ _ ?_
  rintro ⟨i,j⟩
  simp only [wave,twice,pair,Matrix.mul_apply,conjTranspose_apply,star_trivial,
    Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
  simp only [mul_comm]
end Quantum
