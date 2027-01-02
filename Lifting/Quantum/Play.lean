import Lifting.Quantum.Output
/-! Interactive real quantum strategies in history Gram form. The active party
sends a register of dimension 2^b. The passive party appends its basis, giving
the next active Gram B ⊗ I. The answer table is always in active-first order. -/
noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap
open scoped BigOperators MatrixOrder
set_option maxHeartbeats 1200000
variable {n q d r p : ℕ} {Z R J : Type} [Fintype Z] [Fintype R] [Fintype J]
  {D u E : ℝ}

inductive Play (n : ℕ) (Z : Type) [Fintype Z] :
    {R : Type} → [Fintype R] → Table n R → Table n R → ℕ → ℕ → Answers n Z → Prop
| stop {R : Type} [Fintype R] {A B : Table n R} (C : Z → Table n R)
    (hp : ∀ a x, (C a x).PosSemidef) (hc : ∀ x, ∑ a, C a x = A x) :
    Play n Z A B 0 0 (fun a x y => dot (C a x) (B y))
| send {R : Type} [Fintype R] {A B : Table n R} {b r q : ℕ} (hb : 0 < b)
    (T : Table n (R × Fin (2^b))) (hp : ∀ x, (T x).PosSemidef) (hs : Sends A T)
    {P : Answers n Z} (rest : Play n Z (carry (Fin (2^b)) B) T r q P) :
    Play n Z A B (r+1) (b+q) (trans P)

lemma Play.rounds {A B : Table n R} {P : Answers n Z} (h : Play n Z A B r q P) :
    r ≤ q := by
  induction h with
  | stop => exact le_rfl
  | send _ _ _ _ _ ih => omega

def Small (A : Table n R) := ∀ x, (A x).trace ≤ (Fintype.card R : ℝ)

lemma Sends.small {M : Type} [Fintype M] [Nonempty M] {A : Table n R}
    {T : Table n (R × M)} (hs : Sends A T) (ha : Small A) : Small T := by
  intro x
  rw [Matrix.trace,Fintype.sum_prod_type]
  unfold Sends at hs
  simp only [diag_apply,hs,Fintype.card_prod,Nat.cast_mul]
  exact (ha x).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos))

lemma carry_small {M : Type} [Fintype M] [DecidableEq M] {B : Table n R}
    (hb : Small B) : Small (carry M B) := by
  intro x
  simp only [Matrix.trace, Fintype.sum_prod_type,diag_apply,carry,Matrix.of_apply,
    ite_true,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,Fintype.card_prod,Nat.cast_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hb x) (Nat.cast_nonneg _)

lemma Good.enlarge {A : Table n R} {F : Frame n J R} (h : Good A F d D u)
    (hd : 1 ≤ D) (hu : 0 ≤ u) : Good A F d (D^2) (D*u) := by
  obtain ⟨H,hH,he⟩ := h.low
  refine ⟨h.fits,fun w => (h.bound w).trans ?_,H,hH,he.trans ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
  · exact pow_le_pow_left₀ hu (le_mul_of_one_le_left hu hd) _

lemma Prepared.mono {P : Word n → Z → ℝ} {e : ℝ}
    (h : Prepared q P E) (he : E ≤ e) : Prepared q P e := by
  obtain ⟨I,_,v,⟨K,_,y,hy,hz⟩,hm⟩ := h
  exact ⟨I,_,v,⟨K,_,y,hy,fun z => (hz z).trans he⟩,hm⟩

def toll (D u : ℝ) := 8 * loss (D^2) (D*u)

lemma step {A B : Table n R} {G : Frame n J R} {b : ℕ}
    {T : Table n (R × Fin (2^b))} {I : Type} [Fintype I]
    {F : Frame n I (R × Fin (2^b))}
    (hd : 1 ≤ D) (hu : 0 ≤ u) (hm : (Fintype.card (Fin (2^b)) : ℝ) ≤ D)
    (hs : Sends A T) (hg : Good B G d D u) (hf : Good T F d D u)
    (hx : AtCut p E A G) :
    AtCut (p+(d+d)) (2*E+toll D u) (carry (Fin (2^b)) B) F := by
  obtain ⟨K,_,v,hv,he⟩ := hx
  let U := receive (Fin (2^b)) G
  have h : Near p (fun z => pack (wave F U z)) E := by
    apply hv.free
    intro z t
    rw [he,wave_ip hf.fits]
    exact (hs.transfer G z t).symm
  have h' := receiveGood hg hd hm
  have ha := relay (hf.enlarge hd hu) h' (mul_nonneg (by linarith) hu) h
  rw [show 2*E+2*(4*loss (D^2) (D*u)) = 2*E+toll D u by unfold toll; ring] at ha
  exact ⟨_,inferInstance,_,ha,wave_ip h'.fits F⟩

theorem Play.simulate {A B : Table n R} {P : Answers n Z} (h : Play n Z A B r q P)
    (hd : 1 ≤ D) (hu : 0 ≤ u) (s : Supply n d D u)
    (hr : (Fintype.card R : ℝ)*2^q ≤ D) (hR : 1 ≤ (Fintype.card R : ℝ))
    (ha : Small A) (hb : Small B)
    {G : Frame n J R} (hg : Good B G d D u) (hx : AtCut p E A G) :
    Prepared (p+r*(d+d)) (law P) (2^r*(E+toll D u)) := by
  induction h generalizing J p E with
  | stop C hp hc =>
    rw [zero_mul,add_zero,pow_zero,one_mul]
    exact (finish hx hg.fits C hp hc).mono (le_add_of_nonneg_right
      (by unfold toll loss; have : 0 ≤ D := (by linarith); positivity))
  | @send R _ A B b r q hb' T hp hs P rest ih =>
    let M := Fin (2^b)
    have hcard : (Fintype.card (R × M) : ℝ)*2^q ≤ D := by
      simpa only [M,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        pow_add,mul_assoc] using hr
    have hsize : (Fintype.card (R × M) : ℝ) ≤ D :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))) hcard
    have hm : (Fintype.card M : ℝ) ≤ D := by
      rw [Fintype.card_prod,Nat.cast_mul] at hsize
      exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hR).trans hsize
    have ht := hs.small ha
    obtain ⟨I,_,F,hf⟩ := s _ T hp (fun x => (ht x).trans (hsize.trans (by nlinarith))) hsize
    have hn := step hd hu hm hs hg hf hx
    have hR' : 1 ≤ (Fintype.card (R × M) : ℝ) := by
      rw [Fintype.card_prod,Nat.cast_mul]
      exact one_le_mul_of_one_le_of_one_le hR (by exact_mod_cast Fintype.card_pos)
    have he := ih hcard hR' (carry_small hb) ht hf hn
    rw [law_trans,show p+(r+1)*(d+d)=p+(d+d)+r*(d+d) by ring,
        show (2:ℝ)^(r+1)*(E+toll D u)=2^r*(2*E+toll D u+toll D u) by ring]
    exact he
end Quantum
