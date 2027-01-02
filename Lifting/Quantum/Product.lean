import Lifting.Quantum.Translate
import Lifting.Quantum.Local
noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap
open scoped BigOperators
variable {n d q : ℕ} {D u E : ℝ} {R I J : Type} [Fintype R] [Fintype I] [Fintype J]
set_option maxHeartbeats 800000

def pair (A : Matrix I R ℝ) (B : Matrix J R ℝ) := A * Bᴴ

lemma pmass (A : Matrix I R ℝ) (B : Matrix J R ℝ) :
    frobSq (pair A B) ≤ frobSq A * frobSq B := by
  simp only [frobSq,pair,Matrix.mul_apply,conjTranspose_apply,star_trivial]
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq univ _ _

lemma pairdiff (A H : Matrix I R ℝ) (B K : Matrix J R ℝ)
    (hA : frobSq A ≤ D^2) (hB : frobSq B ≤ D^2) :
    frobSq (pair A B - pair H K) ≤
    2*D^2*frobSq (A-H) + 4*D^2*frobSq (B-K) + 4*frobSq (A-H)*frobSq (B-K) := by
  have h : pair A B - pair H K = pair (A-H) B - pair H (K-B) := by
    unfold pair
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]; abel
  have he : frobSq (K-B) = frobSq (B-K) := by
    simp only [frobSq,Matrix.sub_apply,← neg_sub (B _ _) (K _ _),neg_sq]
  have hh := frob_sub A (A-H)
  rw [sub_sub_cancel] at hh
  rw [h]
  have h1 := (pmass (A-H) B).trans (mul_le_mul_of_nonneg_left hB (frobSq_nonneg _))
  have h2 := pmass H (K-B)
  rw [he] at h2
  have h3 := mul_le_mul_of_nonneg_right
    (hh.trans (show 2*frobSq A+2*frobSq (A-H) ≤ 2*D^2+2*frobSq (A-H) by linarith))
    (frobSq_nonneg (B-K))
  linarith only [h1,h2,h3,frob_sub (pair (A-H) B) (pair H (K-B))]

def wave (F : Frame n I R) (G : Frame n J R) (z : Word n) : Wave n (I × J) :=
  fun w p => pair (F w) (G (turn z w)) p.1 p.2

lemma rms {a : Obs n → ℝ} (h : (𝔼 w, (a w)^2) ≤ u^2) (hu : 0 ≤ u) :
    (𝔼 w, a w) ≤ u := by
  have c := expect_mul_sq_le_sq_mul_sq univ a (fun _ => (1:ℝ))
  simp only [one_pow,mul_one,Fintype.expect_const] at c
  exact le_of_sq_le_sq (c.trans h) hu

def loss (D u : ℝ) := 6*D^2*u+4*u^2

lemma waverr (F H : Frame n I R) (G K : Frame n J R)
    (hF : ∀ w, frobSq (F w) ≤ D^2) (hG : ∀ w, frobSq (G w) ≤ D^2)
    (h : (𝔼 w, frobSq (F w-H w)^2) ≤ u^2)
    (k : (𝔼 w, frobSq (G w-K w)^2) ≤ u^2) (hu : 0 ≤ u) (z : Word n) :
    err (pack (wave F G z)) (pack (wave H K z)) ≤ loss D u := by
  let a := fun w => frobSq (F w-H w)
  let b := fun w => frobSq (G (turn z w)-K (turn z w))
  have hb : (𝔼 w, (b w)^2) ≤ u^2 :=
    (turn_avg z (fun w => frobSq (G w-K w)^2)).trans_le k
  have hm : (𝔼 w, a w*b w) ≤ u^2 := by
    apply le_of_sq_le_sq ((expect_mul_sq_le_sq_mul_sq univ a b).trans _) (sq_nonneg _)
    rw [sq (u^2)]
    exact mul_le_mul h hb (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  rw [pack_err]
  simp only [wave,Fintype.sum_prod_type]
  apply (expect_le_expect (s:=univ)
    (g:=fun w => 2*D^2*a w + 4*D^2*b w + 4*a w*b w)
    (fun w _ => pairdiff (F w) (H w) (G (turn z w)) (K (turn z w)) (hF _) (hG _))).trans
  simp only [expect_add_distrib,mul_assoc 4 (a _),← mul_expect]
  unfold loss
  have ha' : (𝔼 w, a w) ≤ u := rms h hu
  linarith only [mul_le_mul_of_nonneg_left ha' (sq_nonneg D),
    mul_le_mul_of_nonneg_left (rms hb hu) (sq_nonneg D),hm]

theorem relay {A B : Table n R} {F : Frame n I R} {G : Frame n J R}
    (hf : Good A F d D u) (hg : Good B G d D u) (hu : 0 ≤ u)
    (hx : Near q (fun z => pack (wave F G z)) E) :
    Near (q+(d+d)) (fun z => pack (wave G F z)) (2*E+2*(4*loss D u)) := by
  obtain ⟨H,hH,h⟩ := hf.low
  obtain ⟨K,hK,k⟩ := hg.low
  have low (z : Word n) (w : Obs n) (p : I × J) :
      DegreeLT (d+d) (fun t => wave H K z (act t w) p) := by
    simp only [wave,pair,Matrix.mul_apply,conjTranspose_apply,star_trivial]
    refine sum_closed _ .zero (fun _ _ => DegreeLT.add) univ
      (fun i t => H (act t w) p.1 i * K (turn z (act t w)) p.2 i) ?_
    intro i
    exact prodLow ((hH p.1 i).comp (fun j b => ((w j).1,(w j).2.1,(w j).2.2 ^^ b)))
      ((hK p.2 i).comp (fun j b => flip (z j) ((w j).1,(w j).2.1,(w j).2.2 ^^ b)))
  apply (translate (l:=wave H K) hx low (waverr F H G K hf.bound hg.bound h k hu)).free
  intro z t
  rw [pack_ip,pack_ip]
  refine expect_congr rfl fun w _ => Fintype.sum_equiv (Equiv.prodComm I J) _ _ ?_
  rintro ⟨i,j⟩
  simp only [wave,twice,pair,Matrix.mul_apply,conjTranspose_apply,star_trivial,
    Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
  simp only [mul_comm]
end Quantum
