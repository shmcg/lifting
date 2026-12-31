import Lifting.Balanced.SOSEnd
/-! Exact local frames with simultaneous fourth-mean approximation. -/
noncomputable section
namespace Quantum
open Finset Matrix Balanced.Swap SmoothLift.Projection
open scoped MatrixOrder
set_option maxHeartbeats 1000000
variable {I α β J R : Type} [Fintype I] [DecidableEq I] [Fintype α]
    [Fintype β] [Fintype J] [Fintype R] [DecidableEq α] [DecidableEq β]

def cat (A : Matrix J R ℝ) (B : Matrix R R ℝ) : Matrix (J ⊕ R) R ℝ :=
  Matrix.of (Sum.elim (fun j => A j) (fun j => B j))

lemma catGram (A : Matrix J R ℝ) (B : Matrix R R ℝ) :
    (cat A B)ᴴ * cat A B = Aᴴ*A + Bᴴ*B := by
  ext
  simp [Function.swap, cat, Matrix.mul_apply, Fintype.sum_sum_type]

lemma catDiff (A H : Matrix J R ℝ) (B : Matrix R R ℝ) :
    Balanced.Swap.frobSq (cat A B - cat H 0) = Balanced.Swap.frobSq (A - H) + Balanced.Swap.frobSq B := by
  simp [cat, Balanced.Swap.frobSq, Fintype.sum_sum_type]

lemma trBound (A : Matrix R R ℝ) :
    A.trace ^ 2 ≤ Fintype.card R * Balanced.Swap.frobSq A := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : R => (1:ℝ)) (fun i => A i i)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _))
  exact single_le_sum (f:=fun j => A i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)

lemma residual [DecidableEq R] (A : Matrix R R ℝ) (h : 0 ≤ A) :
    ∃ B : Matrix R R ℝ, Bᴴ * B = A := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  exact ⟨B,hB.symm⟩

theorem transportFrames
    (k : I → β → α → ℝ) (hk : ∀ i b a, 0 ≤ k i b a) (hk1 : ∀ i b, ∑ a, k i b a = 1)
    (p : I → β → ℝ) (hp : ∀ i b, 0 ≤ p i b)
    (F L : (I → α) → Matrix J R ℝ)
    {d : ℕ} (hL : ∀ j u, DegreeLT d (fun x => L x j u)) :
    ∃ G H : (I → β) → Matrix ((I → β → α) × J) R ℝ,
      (∀ y, (G y)ᴴ * G y = ∑ x : I → α, (∏ i, k i (y i) (x i)) • ((F x)ᴴ * F x)) ∧
      (∀ j u, DegreeLT d (fun y => H y j u)) ∧
      (∑ y : I → β, (∏ i, p i (y i)) * Balanced.Swap.frobSq (G y - H y)^2) ≤
      ∑ x : I → α, (∏ i, ∑ b, p i b * k i b (x i)) * Balanced.Swap.frobSq (F x - L x)^2 := by
  let S := fun x => (F x)ᴴ * F x
  let q := fun (i : I) (v : β → α) => ∏ b, k i b (v b)
  let φ := fun (t : I → β → α) (i : I) (b : β) => t i b
  have hm (i : I) (b : β) (a : α) :
      (∑ v : β → α, if v b = a then q i v else 0) = k i b a :=
    sample_table (k i) (hk1 i) b a
  have hq (t : I → β → α) : 0 ≤ ∏ i, q i (t i) :=
    prod_nonneg fun i _ => prod_nonneg fun b _ => hk i b _
  have hpp (y : I → β) : 0 ≤ ∏ i, p i (y i) := prod_nonneg fun i _ => hp i _
  have law (g : (I → α) → ℝ) :
      (∑ y : I → β, (∏ i, p i (y i)) * ∑ t : I → β → α,
        (∏ i, q i (t i)) * g (SmoothLift.Projection.image φ t y)) =
      ∑ x : I → α, (∏ i, ∑ b, p i b * k i b (x i)) * g x := by
    simpa only [SmoothLift.Projection.image, φ, hm] using! product_law p q (fun _ v b => v b) g
  have kernel (y : I → β) :
      (∑ t : I → β → α, (∏ i, q i (t i)) • S (SmoothLift.Projection.image φ t y)) =
      ∑ x : I → α, (∏ i, k i (y i) (x i)) • S x := by
    ext u v
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, SmoothLift.Projection.image, φ, hm] using!
      independent_draw q (fun i t => t (y i)) (fun x => S x u v)

  let P := fun t : I → β → α => ∏ i, q i (t i)
  have h1 : ∑ t, P t = 1 := by
    unfold P
    rw [← Fintype.prod_sum q]
    refine prod_eq_one fun i _ => ?_
    unfold q
    rw [← Fintype.prod_sum (k i)]
    exact prod_eq_one fun b _ => hk1 i b
  refine ⟨stack P φ F, stack P φ L, fun y => ?_, fun j u => .smul _ ((hL j.2 u).comp (φ j.1)), ?_⟩
  · rw [stacked_gram P hq φ]; exact kernel y
  rw [← law (fun x => Balanced.Swap.frobSq (F x - L x)^2)]
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hpp y)
  have he : stack P φ F y - stack P φ L y = stack P φ (F-L) y := by
    ext; simp [stack,mul_sub]
  rw [he, ← Balanced.Swap.trace_gram, stacked_gram P hq φ, trace_sum]
  simp only [trace_smul, smul_eq_mul, Balanced.Swap.trace_gram, Pi.sub_apply]
  exact jensen_sq P hq h1 (fun t => Balanced.Swap.frobSq (F (SmoothLift.Projection.image φ t y) - L (SmoothLift.Projection.image φ t y)))
end Quantum

namespace Balanced.Swap
set_option linter.concreteInstances false
variable [sys : SmoothLift.System]
open Finset Matrix SmoothLift.Switch SmoothLift.FinalDegree
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {r J : Type} [Fintype r] [Fintype J]
    {a b L η δ : ℝ}
variable [DecidableEq r]
set_option maxHeartbeats 800000 in
theorem last_shrink_psd (ha : 0 < a) (hab : a < b) (hη : 0 < η) (hδ : 0 ≤ δ)
    (A : (Fin n → X) → Mat r) (hp : ∀ x, (A x).PosSemidef) (ht : ∀ x, (A x).trace ≤ 1)
    (V : W n → Matrix J r ℝ)
    (hev : gram V = Kmat 0 a (input A) + η • (1 : W n → Mat r))
    (he : (Kmat 0 b (input A) + η • (1 : W n → Mat r)) - gram (cut a b L V) ≤
        δ • (Kmat 0 b (input A) + η • (1 : W n → Mat r))) :
    ∃ T : W n → Matrix J r ℝ, (∀ x, frobSq (T x) ≤ 1) ∧
      (∀ x, frobSq (cut a b L T x) ≤ 1) ∧ gram (cut a b L T) ≤ Kmat 0 b (input A) ∧
      (∀ x, frobSq (Kmat 0 b (input A) x - gram (cut a b L T) x)
        ≤ 3*η + 2*δ*(1+η)) := by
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
    (fun x => psd_le_one (hp x).nonneg (ht x))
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
  refine ⟨T, fun x => ?_, fun x => ?_, ht1, fun x => ?_⟩
  · rw [← trace_gram]
    exact (trace_mono (hgram x)).trans (Ktrace ha A ht x)
  · rw [← trace_gram]
    exact (trace_mono (ht1 x)).trans (Ktrace hb A ht x)
  · refine small_frob (by positivity) (sub_nonneg.mpr (ht1 x)) (ht3 x) ?_
    exact (trace_mono (sub_le_self _ (posSemidef_conjTranspose_mul_self _).nonneg)).trans
      (Ktrace hb A ht x)

open SmoothLift.Reconstruct
theorem cut_pair (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hL : 0 ≤ L)
    (hη : 0 < η) (hδ : 0 ≤ δ) (hlast : SmoothLift.End.LastCut n r a b L η δ)
    {C c : ℝ} (hfour : Fourth (rate a b) C c)
    (A : (Fin n → X) → Mat r) (hp : ∀ x, (A x).PosSemidef)
    (ht : ∀ x, (A x).trace ≤ 1) (d : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (F H : W n → Matrix J r ℝ),
      (∀ x, (F x)ᴴ * F x = Kmat 0 b (input A) x) ∧
      (∀ i j, DegreeLT d (fun w => H w i j)) ∧
      (∑ w, μ b w * frobSq (F w - H w)^2) ≤ (Fintype.card r + 1 : ℝ) *
        stageError η δ (C * Real.exp L * Real.exp (-c*d)) := by
  obtain ⟨J,_,V,hV,_,he⟩ := hlast A hp (fun x => psd_le_one (hp x).nonneg (ht x))
  obtain ⟨T,htT,hF,hps,hE⟩ := last_shrink_psd ha hab hη hδ A hp ht V hV he
  obtain ⟨H,hH,h⟩ := fourth_cut ha hab hb hL hfour T htT hF d
  let F := cut a b L T
  let D := fun x => Kmat 0 b (input A) x - (F x)ᴴ * F x
  choose B hB using fun x => Quantum.residual (D x) (sub_nonneg.mpr (hps x))
  refine ⟨_,inferInstance,fun x => Quantum.cat (F x) (B x),fun x => Quantum.cat (H x) 0,
    fun x => ?_, ?_, ?_⟩
  · rw [Quantum.catGram,hB]; unfold D; abel
  · rintro (i|i) j
    · exact hH i j
    · exact .zero
  let e := 3*η + 2*δ*(1+η)
  let N : ℝ := Fintype.card r
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have he0 : 0 ≤ e := by unfold e; positivity
  have haux (x) : frobSq (B x)^2 ≤ N*e := by
    rw [← trace_gram,hB]
    exact (Quantum.trBound _).trans (mul_le_mul_of_nonneg_left (hE x) hn)
  have m := SmoothLift.Tensor.mass_nonneg (fun _ : Fin n => law_nn (ha.trans hab).le hb)
  simp_rw [Quantum.catDiff]
  apply (sum_le_sum (g:=fun x => μ b x * (2*frobSq (F x-H x)^2 + 2*(N*e)))
    (fun x _ => mul_le_mul_of_nonneg_left (by
      nlinarith only [sq_nonneg (frobSq (F x-H x) - frobSq (B x)), haux x]) (m x))).trans
  simp only [mul_add,mul_left_comm (μ b _) (2:ℝ), sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, muSum, one_mul]
  let Z := C * Real.exp L * Real.exp (-c*d)
  have hz : 0 ≤ Z := le_trans (sum_nonneg fun x _ => mul_nonneg (m x) (sq_nonneg _)) h
  change 2 * (∑ x, μ b x * frobSq (F x-H x)^2) + 2*(N*e) ≤ (N+1)*(2*e+12*Real.sqrt Z+8*Z)
  change (∑ x, μ b x * frobSq (F x-H x)^2) ≤ Z at h
  nlinarith [Real.sqrt_nonneg Z,mul_nonneg hn hz,mul_nonneg hn (Real.sqrt_nonneg Z)]
end Balanced.Swap
namespace SmoothLift
open Finset Matrix Switch FinalDegree Corrected
set_option linter.concreteInstances false
variable [sys : System]
namespace End
variable {n : ℕ} {r J : Type} [Fintype r] [Fintype J]

def post (A : (Fin n → X) → Mat r) (w : Fin n → Y) :=
  ∑ x : Fin n → X, (∏ i, sys.posterior (w i) (x i)) • A x

def Pair (A : (Fin n → X) → Mat r) (d : ℕ) (E : ℝ) :=
  ∃ (U : Type) (_ : Fintype U) (G H : (Fin n → Y) → Matrix U r ℝ),
    (∀ w, (G w)ᴴ * G w = post A w) ∧
    (∀ i j, Balanced.Swap.DegreeLT d (fun w => H w i j)) ∧
    (∑ w, (∏ i, sys.output (w i)) * Balanced.Swap.frobSq (G w - H w)^2) ≤ E

lemma carry {b E : ℝ} {d : ℕ} (hb : 0 < b) (hb' : b ≤ 1)
    (A : (Fin n → X) → Mat r) (F L : W n → Matrix J r ℝ)
    (hF : ∀ x, (F x)ᴴ * F x = Kmat 0 b (input A) x)
    (hL : ∀ i j, Balanced.Swap.DegreeLT d (fun w => L w i j))
    (he : (∑ w, Reconstruct.μ b w *
      Balanced.Swap.frobSq (F w - L w)^2) ≤ E) : Pair A d E := by
  have hk (y : Y) (z : I) : 0 ≤ kernel b y z := by
    cases z with
    | inl x => exact mul_nonneg (sub_nonneg.mpr hb') (sys.knn _ _)
    | inr y => simp only [kernel]; split <;> positivity
  have htarget (y : Fin n → Y) :
      (∑ z : W n, (∏ i, kernel b (y i) (z i)) • Kmat 0 b (input A) z) =
      ∑ x : Fin n → X, (∏ i, sys.posterior (y i) (x i)) • A x := by
    rw [← initial, ← tower_Kmat 0 b 1 hb]
    simp only [Kmat, div_one, embed, kernelAll]
  obtain ⟨G,H,hG,hH,h⟩ := Quantum.transportFrames (I:=Fin n)
    (fun _ => kernel b) (fun _ => hk) (fun _ => kernel_one b)
    (fun _ => sys.output) (fun _ => sys.onn) F L hL
  simp_rw [hF,htarget] at hG
  simp_rw [earlier_law] at h
  exact ⟨_,inferInstance,G,H,hG,hH,h.trans he⟩

theorem frames :
    ∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ (n d : ℕ) (r : Type) [Fintype r] [DecidableEq r]
      (A : (Fin n → X) → Mat r), (∀ x, (A x).PosSemidef) → (∀ x, (A x).trace ≤ 1) →
      Pair A d ((Fintype.card r + 1 : ℝ) * (K * Real.exp (-k * d))^2) := by
  have hρ := sys.lt
  have hν : 0 < Local.degreeTilt 0 (1/32) sys.ρ := by
    have h : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    exact Real.log_pos (lt_add_of_pos_right _ (mul_pos (mul_pos h (sub_pos.mpr hρ))
      (by norm_num)))
  obtain ⟨C,c,hC,hc,hfour⟩ := Balanced.Swap.fourth _ hν
  obtain ⟨K,k,hK,hk,hscale⟩ := choose_scale hC hc
  refine ⟨K,k,hK,hk,?_⟩
  intro n d r _ _ A hp ht
  obtain ⟨m,hL,hE⟩ := hscale d
  have hν' : rate (time m m) (time m (m+1)) = Local.degreeTilt 0 (1/32) sys.ρ := by
    simp only [rate, Local.degreeTilt, last_length, sub_zero]
  have hh : Balanced.Swap.Fourth (rate (time m m) (time m (m+1))) C c := by
    rw [hν']
    exact hfour
  have hb : time m (m+1) ≤ 1 := by linarith [time_hi m]
  obtain ⟨J,_,F,L,hF,hdeg,he⟩ := Balanced.Swap.cut_pair
    (time_pos m m) (time_strict m m) hb hL (η_pos m)
    (Scales.delta_bounds (m+1)).1.le (last_cut m n r) hh A hp ht d
  exact carry (time_pos m (m+1)) hb A F L hF hdeg
    (he.trans (mul_le_mul_of_nonneg_left hE (by positivity)))
end End
end SmoothLift
