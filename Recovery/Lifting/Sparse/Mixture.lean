import Lifting.Sparse.Shift

/-!
# A bounded mixture of sparse roots

Each root of the original SOS can be sparsified by averaging signed
characters. We keep track of the total mass and a pointwise bound on
every square. Unused budget is assigned to a constant root.
-/
noncomputable section
namespace Arbitrary.Sparse
open Finset
open Balanced (Word fourier chi)
open Balanced.Swap (DegreeLT Masks)
open scoped BigOperators

variable {n d m : ℕ} {B W T : ℝ} {q p : Word n → ℝ}

lemma RootSupport.smul (c : ℝ) (hp : RootSupport m p) :
    RootSupport m (fun z => c * p z) := by
  obtain ⟨U,hu,hf⟩ := hp
  refine ⟨U, hu, ?_⟩
  intro s hs
  have e : fourier (fun z => c * p z) s = c * fourier p s := by
    simp only [fourier, mul_assoc, ← mul_expect]
  rw [e, hf s hs, mul_zero]

private def Mix (d m : ℕ) (B W : ℝ) (q : Word n → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : J → ℝ) (p : J → Word n → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = W ∧ (∀ i, DegreeLT d (p i)) ∧
    (∀ i, RootSupport m (p i)) ∧ (∀ i z, (p i z)^2 ≤ B) ∧
    (∀ z, (∑ i, a i * (p i z)^2) = q z)

private lemma Mix.zero : Mix (n := n) d m B 0 (fun _ => 0) := by
  exact ⟨Empty, inferInstance, fun _ => 0, fun _ _ => 0, by simp, by simp, by simp, by simp,
    by simp, by simp⟩

private lemma Mix.single (hp : DegreeLT d p) (hs : RootSupport m p)
    (hb : ∀ z, p z ^ 2 ≤ B) : Mix d m B 1 (fun z => p z ^ 2) := by
  exact ⟨Unit, inferInstance, fun _ => 1, fun _ => p, by simp, by simp, fun _ => hp,
    fun _ => hs, fun _ => hb, by simp⟩

private lemma Mix.scale (h : Mix d m B W q) {a : ℝ} (ha : 0 ≤ a) :
    Mix d m B (a*W) (fun z => a * q z) := by
  obtain ⟨I,hI,w,p,hw,ht,hp,hs,hb,he⟩ := h
  refine ⟨I, hI, fun i => a * w i, p, fun i => mul_nonneg ha (hw i),
     by rw [← mul_sum, ht], hp, hs, hb, fun z => ?_⟩
  simp only [mul_assoc, ← mul_sum, he]

private lemma Mix.add (hp : Mix d m B W p) (hq : Mix d m B T q) :
    Mix d m B (W+T) (fun z => p z + q z) := by
  obtain ⟨I,hI,a,r,ha,ht,hr,hs,hb,he⟩ := hp
  obtain ⟨J,hJ,b,s,hb',ht',hr',hs',hb'',he'⟩ := hq
  refine ⟨I ⊕ J, inferInstance, Sum.elim a b, Sum.elim r s,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => Sum.rec ha hb' i
  · simp [Fintype.sum_sum_type, ht, ht']
  · exact fun i => Sum.rec hr hr' i
  · exact fun i => Sum.rec hs hs' i
  · exact fun i => Sum.rec hb hb'' i
  · intro z
    simp [Fintype.sum_sum_type, he, he']

private lemma Mix.sum {J : Type} [Fintype J] {w : J → ℝ} {f : J → Word n → ℝ}
    (h : ∀ i, Mix d m B (w i) (f i)) :
    Mix d m B (∑ i, w i) (fun z => ∑ i, f i z) := by
  classical
  unfold Mix at h
  choose I inst a p hp using h
  let _ : ∀ i, Fintype (I i) := inst
  refine ⟨Sigma I, inferInstance, fun u => a u.1 u.2, fun u => p u.1 u.2,
    fun u => (hp u.1).1 u.2, ?_, fun u => (hp u.1).2.2.1 u.2,
    fun u => (hp u.1).2.2.2.1 u.2, fun u => (hp u.1).2.2.2.2.1 u.2, ?_⟩
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => (hp i).2.1
  · intro z
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => (hp i).2.2.2.2.2 z

private lemma Mix.scaleRoots (h : Mix d m B W q) (c : ℝ) :
    Mix d m (c^2 * B) W (fun z => c^2 * q z) := by
  obtain ⟨I,hI,a,p,ha,ht,hp,hs,hb,he⟩ := h
  refine ⟨I,hI,a,fun i z => c * p i z,ha,ht,fun i => .smul _ (hp i),
    fun i => (hs i).smul c, ?_, ?_⟩
  · intro i z
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hb i z) (sq_nonneg _)
  · intro z
    simp only [mul_pow, mul_left_comm (a _) (c^2), ← mul_sum, he]

/-- Second moment of the sample sum, retaining a mass-one representation.
The offset already contains at most j terms and k more draws remain. -/
private lemma mixMoment (hp : DegreeLT d p) {L : ℝ}
    (hL : L = ∑ s, |fourier p s|) (hl : 0 < L)
    (k : ℕ) {j : ℕ} {u : Word n → ℝ} (hu : DegreeLT d u)
    (hs : RootSupport j u) (hb : ∀ z, |u z| ≤ j * L) (hj : j + k ≤ m) :
    Mix d m ((m * L)^2) 1 (fun z => (u z + k * p z)^2 + k * (L^2 - p z ^ 2)) := by
  induction k generalizing j u with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Mix.single hu (hs.mono (by omega)) (fun z => ?_)
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (hb z).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show j ≤ m by omega)) hl.le)
  | succ k ih =>
    have ha : (∑ s, |fourier p s| / L) = 1 := by rw [← sum_div, ← hL, div_self hl.ne']
    simp only [Nat.cast_succ]
    simp_rw [← walsh_moment hL hl]
    rw [← ha]
    apply Mix.sum
    intro s
    by_cases h : fourier p s = 0
    · simp only [h, abs_zero, zero_div, zero_mul]
      exact Mix.zero
    have hd : s.card < d := lt_of_not_ge fun h' => h (high_zero hp _ h')
    have hab (z : Word n) :
        |u z + L * drawSign (fourier p s) * chi s z| ≤ ((j+1:ℕ):ℝ) * L := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, chi_abs, abs_of_pos hl, Nat.cast_add, Nat.cast_one,
        show |drawSign (fourier p s)| = 1 from by unfold drawSign; split <;> simp]
      linarith only [hb z]
    have hstep := ih (.add hu (.smul _ (walsh_degree hd)))
      (hs.addWalsh (L * drawSign (fourier p s)) s) hab (by omega)
    simpa only [mul_one] using hstep.scale (div_nonneg (abs_nonneg (fourier p s)) hl.le)

/-- The square of a root with norm L consumes mixture mass L²/B. -/
private lemma mixSquare (hm : 1 ≤ m) (hB : 0 < B) (hp : DegreeLT d p) :
    Mix d m B ((∑ s, |fourier p s|)^2 / B)
      (fun z => (1 - 1 / (m:ℝ)) * (p z)^2 + (∑ s, |fourier p s|)^2 / (m:ℝ)) := by
  set L := ∑ s, |fourier p s| with hL
  have hn : 0 ≤ L := hL.symm ▸ sum_nonneg fun _ _ => abs_nonneg _
  rcases hn.eq_or_lt with h|h
  · have hz (z : Word n) : p z = 0 :=
      abs_nonpos_iff.mp ((abs_le_fourier p z).trans (by rw [← hL, h]))
    simp only [hz, ← h, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, mul_zero, add_zero]
    exact Mix.zero
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht := mixMoment hp hL h m .zero RootSupport.zero (by simp) (show 0+m ≤ m by omega)
  have hn' := (ht.scaleRoots (√B / (m * L))).scale
    (div_nonneg (sq_nonneg L) hB.le)
  have hdiv : (√B / ((m:ℝ) * L))^2 * (m * L)^2 = B := by
    rw [div_pow, div_mul_cancel₀ _ (by positivity), Real.sq_sqrt hB.le]
  rw [hdiv, mul_one] at hn'
  convert hn' using 1
  funext z
  rw [div_pow, Real.sq_sqrt hB.le]
  field_simp
  ring

/-- Retain the exact affine formula even when the available budget is not
saturated. Give the leftover probability to the constant root √(B/m). -/
theorem bounded_mixture_exact (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 0 < B) (hq : Budget d q B) :
    ∃ (J : Type) (_ : Fintype J) (a : J → ℝ) (p : J → Word n → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ (∀ i, DegreeLT d (p i)) ∧
      (∀ i, RootSupport m (p i)) ∧ (∀ i z, (p i z)^2 ≤ B) ∧
      (∀ z, (∑ i, a i * (p i z)^2) = (1 - 1 / (m:ℝ)) * q z + B / (m:ℝ)) := by
  obtain ⟨J,hJ,a,p,ha,hp,he,hb⟩ := hq
  let T := ∑ i, a i * (∑ s, |fourier (p i) s|)^2
  have ht : Mix d m B (T / B)
      (fun z => (1 - 1 / (m:ℝ)) * q z + T / (m:ℝ)) := by
    have hr := Mix.sum (fun i => (mixSquare hm hB (hp i)).scale (ha i))
    simp only [mul_add, sum_add_distrib, ← mul_div_assoc,
      ← sum_div, mul_left_comm (a _) (1 - 1/(m:ℝ)), ← mul_sum, ← he] at hr
    exact hr
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmb : 0 ≤ B / (m:ℝ) := div_nonneg hB.le (by linarith)
  have hc : Mix (n := n) d m B 1 (fun _ => B / (m:ℝ)) := by
    have h : (∅ : Masks n).card < d := by rw [card_empty]; omega
    have hv : Mix d m B 1 (fun z => (√(B / (m:ℝ)) * chi (∅ : Masks n) z)^2) :=
      Mix.single (.smul _ (walsh_degree h)) (((RootSupport.walsh ∅).mono hm).smul _)
        (fun z => by
          rw [mul_pow, walsh_sq, Real.sq_sqrt hmb, mul_one]
          exact div_le_self hB.le hm')
    simpa only [mul_pow, walsh_sq, Real.sq_sqrt hmb, mul_one] using hv
  have hleft : 0 ≤ 1 - T/B := sub_nonneg.mpr ((div_le_one hB).mpr hb)
  have ht' := ht.add (hc.scale hleft)
  rw [mul_one, add_sub_cancel] at ht'
  change Mix d m B 1 (fun z => (1 - 1/(m:ℝ))*q z + B/(m:ℝ))
  convert ht' using 1
  funext z
  have hm0 : 0 < (m:ℝ) := by linarith
  field_simp
  ring

lemma Budget.pointwise (h : Budget d q B) (z : Word n) : 0 ≤ q z ∧ q z ≤ B := by
  obtain ⟨J,hJ,a,p,ha,_,he,hb⟩ := h
  rw [he]
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _)), ?_⟩
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i)) hb
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_fourier _ _) _

/-- A convex mixture of bounded sparse roots approximating a budgeted SOS.
The bias is bounded by B/m at every input, independently of dimension. -/
theorem bounded_mixture (hd : 1 ≤ d) (hm : 1 ≤ m) (hB : 0 < B) (hq : Budget d q B) :
    ∃ (J : Type) (_ : Fintype J) (a : J → ℝ) (p : J → Word n → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ (∀ i, DegreeLT d (p i)) ∧
      (∀ i, RootSupport m (p i)) ∧ (∀ i z, (p i z)^2 ≤ B) ∧
      (∀ z, |(∑ i, a i * (p i z)^2) - q z| ≤ B / (m:ℝ)) := by
  obtain ⟨J,hJ,a,p,ha,ht,hp,hs,hb,he⟩ := bounded_mixture_exact hd hm hB hq
  refine ⟨J,hJ,a,p,ha,ht,hp,hs,hb,?_⟩
  intro z
  obtain ⟨h0,h1⟩ := hq.pointwise z
  rw [he z, show (1 - 1 / (m:ℝ)) * q z + B / (m:ℝ) - q z =
      (B - q z) / (m:ℝ) by ring]
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) (by positivity))]
  exact div_le_div_of_nonneg_right (sub_le_self B h0) (by positivity)

end Arbitrary.Sparse
