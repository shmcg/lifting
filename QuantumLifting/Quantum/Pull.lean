import Quantum.Bands
noncomputable section
namespace Balanced.Swap
set_option linter.concreteInstances false
variable [sys : SmoothLift.System]
open Finset Matrix SmoothLift.Switch SmoothLift.FinalDegree
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {r J : Type} [Fintype r] [Fintype J]
    {a b L η δ : ℝ}
variable [DecidableEq r]
set_option maxHeartbeats 800000 in
theorem shrink_op (ha : 0 < a) (hab : a < b) (hη : 0 < η) (hδ : 0 ≤ δ)
    (A : (Fin n → X) → Mat r) (hp : ∀ x, (A x).PosSemidef) (ht : ∀ x, A x ≤ 1)
    (V : W n → Matrix J r ℝ)
    (hev : gram V = Kmat 0 a (input A) + η • (1 : W n → Mat r))
    (he : (Kmat 0 b (input A) + η • (1 : W n → Mat r)) - gram (cut a b L V) ≤
        δ • (Kmat 0 b (input A) + η • (1 : W n → Mat r))) :
    ∃ T : W n → Matrix J r ℝ, gram T ≤ 1 ∧
      gram (cut a b L T) ≤ Kmat 0 b (input A) ∧
      Kmat 0 b (input A) - gram (cut a b L T) ≤ (3*η + 2*δ*(1+η)) • (1 : W n → Mat r) := by
  let S := Kmat 0 a (input A)
  let U := Kmat 0 b (input A)
  have hb := ha.trans hab
  have hs : 0 ≤ S := by
    have h := Kmat_mono (le_refl (0:ℝ)) ha.le ha (G := fun _ => (0 : Mat r))
      (H := input A) (fun _ => (hp _).nonneg)
    rw [Kmat_constant] at h
    exact h
  choose T htT herr hchange using
    fun x => remove_floor hη (hs x) (V x) (congrFun hev x)
  have hgram : gram T ≤ S := htT
  have hgram' : S - gram T ≤ η • (1 : W n → Mat r) := herr
  have hdiff : gram (T-V) ≤ η • (1 : W n → Mat r) := hchange
  have hconst : Kmat a b (1 : W n → Mat r) = 1 := Kmat_constant a b 1
  have hsup : U ≤ (1 : W n → Mat r) := SmoothLift.End.target_bound b hb A
    ht
  have htower : Kmat a b S = U := tower_Kmat 0 a b ha (input A)
  have ht0 : gram (cut a b L T) ≤ Kmat a b (gram T) := fun x =>
    sub_nonneg.mp (tail_nonneg ha.le hab.le hb L T x)
  have ht1 : gram (cut a b L T) ≤ U :=
    ht0.trans ((Kmat_mono ha.le hab.le hb hgram).trans_eq htower)
  have htv : tail a b L V ≤ (δ * (1+η)) • (1 : W n → Mat r) := by
    have h : Kmat a b (gram V) = U + η • (1 : W n → Mat r) := by
      rw [hev, Kmat_add, Kmat_smul, hconst]
      exact congrArg (· + η • (1 : W n → Mat r)) htower
    have hu : U + η • (1 : W n → Mat r) ≤ (1+η) • (1 : W n → Mat r) := by
      rw [add_smul, one_smul]
      exact add_le_add hsup le_rfl
    intro x
    rw [tail,h, ← smul_smul]
    exact (he x).trans (SmoothLift.Projection.mono_smul_psd (hu x) hδ)
  have htd : tail a b L (T-V) ≤ η • (1 : W n → Mat r) := by
    have h := Kmat_mono ha.le hab.le hb hdiff
    rw [Kmat_smul, hconst] at h
    intro x
    exact le_trans (sub_le_self _ (posSemidef_conjTranspose_mul_self _).nonneg) (h x)
  have hind := Kmat_mono ha.le hab.le hb hgram'
  rw [Kmat_sub, htower, Kmat_smul, hconst] at hind
  have ht2 := (tail_add ha.le hab.le hb (T-V) V (L:=L)).trans
    (add_le_add (add_le_add htd htd) (add_le_add htv htv))
  rw [sub_add_cancel] at ht2
  have ht3 : U - gram (cut a b L T) ≤ (3*η + 2*δ*(1+η)) • (1 : W n → Mat r) := by
    have h := add_le_add hind ht2
    apply le_trans _ (le_trans h ?_)
    · apply le_of_eq
      change U - gram (cut a b L T) = U - Kmat a b (gram T) + (Kmat a b (gram T) - gram (cut a b L T))
      abel
    · exact le_of_eq (by module)
  exact ⟨T,hgram.trans (SmoothLift.End.target_bound a ha A ht),ht1,ht3⟩
end Balanced.Swap

namespace SmoothLift.End
open Quantum Finset Matrix Switch FinalDegree Projection Balanced.Swap
open scoped MatrixOrder
set_option maxHeartbeats 1600000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [sys : System] {n : ℕ} {J H : Type} [Fintype J] [Fintype H] [DecidableEq H]
abbrev Draw (n : ℕ) := Fin n → Y → I
def pull (b : ℝ) (F : W n → Matrix J H ℝ) :=
  stack (fun s : Draw n => ∏ i, ∏ y, kernel b y (s i y)) (fun s i y => s i y) F
def mixG (b : ℝ) (A : W n → Sq H) (w : Fin n → Y) :=
  ∑ x : W n, (∏ i, kernel b (w i) (x i)) • A x
variable {a b L η δ : ℝ}
lemma kn (hb : 0 < b) (hb' : b ≤ 1) (y : Y) (z : I) : 0 ≤ kernel b y z := by
  cases z with
  | inl x => exact mul_nonneg (sub_nonneg.mpr hb') (sys.knn _ _)
  | inr y => simp only [FinalDegree.kernel]; split <;> positivity
lemma pullG (hb : 0 < b) (hb' : b ≤ 1) (F : W n → Matrix J H ℝ) (w : Fin n → Y) :
    gr (pull b F w) = mixG b (gram F) w := by
  let q := fun (_ : Fin n) (v : Y → I) => ∏ y, kernel b y (v y)
  have hm (i : Fin n) (y : Y) (z : I) :
      (∑ v : Y → I, if v y = z then q i v else 0) = kernel b y z :=
    sample_table (kernel b) (kernel_one b) y z
  have hq (s : Draw n) : 0 ≤ ∏ i, q i (s i) :=
    prod_nonneg fun i _ => prod_nonneg fun y _ => kn hb hb' y _
  unfold gr pull
  rw [stacked_gram _ hq]
  ext i j
  simpa only [mixG,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Projection.image,hm] using!
    independent_draw q (fun i s => s (w i)) (fun x => gram F x i j)
lemma mixBound (hb : 0 < b) (hb' : b ≤ 1) {A B : W n → Sq H} (h : A ≤ B) :
    mixG b A ≤ mixG b B := fun _w => sum_le_sum fun x _ =>
  mono_smul_psd (h x) (prod_nonneg fun _i _ => kn hb hb' _ _)
lemma mixC (b : ℝ) (U : Sq H) (w : Fin n → Y) :
    mixG b (fun _ => U) w = U := by
  rw [mixG,← Finset.sum_smul,← Fintype.prod_sum (fun i => kernel b (w i))]
  simp only [kernel_one,prod_const_one,one_smul]
lemma mixSum (b : ℝ) (A : W n → Sq H) :
    (∑ w : Fin n → Y, (∏ i, sys.output (w i)) • mixG b A w) = ∑ x, Reconstruct.μ b x • A x := by
  simp only [mixG,Finset.smul_sum,smul_smul,← Finset.prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul,← Fintype.prod_sum (fun i y => sys.output y * kernel b y (x i))]
  simp only [earlier_law]; rfl
lemma pullP (b : ℝ) (P : ℕ → W n → Matrix J H ℝ) (t : ℝ) (w : Fin n → Y) :
    poly (fun k => pull b (P k) w) (n+1) t =
    pull b (fun x => poly (fun k => P k x) (n+1) t) w := by
  ext i j
  simp only [poly,pull,Projection.stack,Matrix.sum_apply,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact sum_congr rfl fun k _ => by ring
end SmoothLift.End
