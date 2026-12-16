/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Base

/-!
# Transcript splicing

Triangular discrimination is convex under common averaging. Four transcript
laws on an unplanted input obey a product identity. Together with two
one-bit variations this controls the acceptance gap after planting a common
bit, without conditioning on nonzero transcript probabilities.
-/

@[expose] public section

noncomputable section
namespace UAM

private theorem tri_lower (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * t * (x-y) - t^2 * (x+y) ≤ tri x y := by
  unfold tri
  by_cases h : x+y = 0
  · rw [h, div_zero]
    have : x-y = 0 := by linarith
    simp [this]
  · apply (le_div_iff₀ (show 0 < x+y by positivity)).2
    nlinarith only [sq_nonneg ((x-y)-t*(x+y))]

private theorem tri_tangent (x y : ℝ) :
    ∃ t : ℝ, tri x y = 2 * t * (x-y) - t^2 * (x+y) := by
  by_cases h : x+y = 0
  · exact ⟨0, by simp [tri,h]⟩
  · refine ⟨(x-y)/(x+y), ?_⟩
    unfold tri
    field_simp
    ring

theorem tri_avg {α : Type} [Fintype α] (f g : α → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    tri (avg f) (avg g) ≤ avg (fun i => tri (f i) (g i)) := by
  obtain ⟨t, ht⟩ := tri_tangent (avg f) (avg g)
  rw [ht]
  unfold avg
  have bound := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (s := Finset.univ)
      (fun (i : α) _ => tri_lower (f i) (g i) t (hf i) (hg i)))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at bound
  exact le_trans (by apply le_of_eq; ring) bound

private theorem decr_transfer {p m a r : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hr : 0 ≤ r) (h : r*p = m*a) :
    min m p - r ≤ |p-a| := by
  have nA := abs_nonneg (p-a)
  have dA := le_abs_self (p-a)
  rcases le_or_gt m p with hl|hl
  · rw [min_eq_left hl]
    rcases hp.eq_or_lt with h0|h0
    · linarith
    apply le_of_mul_le_mul_left _ h0
    nlinarith only [h, mul_le_mul_of_nonneg_left dA hm, mul_le_mul_of_nonneg_right hl nA]
  · rw [min_eq_right hl.le]
    apply le_of_mul_le_mul_left _ (lt_of_le_of_lt hp hl)
    nlinarith only [h, mul_le_mul_of_nonneg_left dA hm,
      mul_le_mul_of_nonneg_right hl.le hr]

private theorem cutpaste_deficit {m r s v D E : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hv : 0 ≤ v) (h : m*v = r*s)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (dr : m-r ≤ D) (ds : m-s ≤ E) :
    m-v ≤ D+E := by
  rcases hm.eq_or_lt with h0|hm'
  · linarith
  apply le_of_mul_le_mul_left _ hm'
  rcases le_total s m with hsm|hsm
  · nlinarith only [h, mul_le_mul_of_nonneg_left ds hm, mul_le_mul_of_nonneg_left dr hs,
      mul_le_mul_of_nonneg_right hsm hD]
  · nlinarith only [h, mul_le_mul_of_nonneg_left dr hm, mul_nonneg hm hE,
      mul_le_mul_of_nonneg_right hsm hr]

private theorem splice_local {p q m a b r s v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hm : 0 ≤ m) (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (h2 : r*p = m*a) (h3 : s*q = m*b) (h4 : m*v = r*s) :
    p - v ≤ |m-p| + |m-q| + |p-a| + |q-b| := by
  have dr : m-r ≤ m - min m p + |p-a| := by
    linarith only [decr_transfer hp hm hr h2]
  have ds : m-s ≤ m - min m q + |q-b| := by
    linarith only [decr_transfer hq hm hs h3]
  have h := cutpaste_deficit hm hr hs hv h4
    (add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (abs_nonneg _))
    (add_nonneg (sub_nonneg.mpr (min_le_left _ _)) (abs_nonneg _)) dr ds
  have ha : p - min m p ≤ |m-p| := by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    exact le_min (by linarith only [neg_le_abs (m-p)]) (by linarith only [abs_nonneg (m-p)])
  have hb : m - min m q ≤ |m-q| := by
    rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
    exact le_min (by linarith only [abs_nonneg (m-q)]) (by linarith only [le_abs_self (m-q)])
  linarith only [h, ha, hb]

private theorem abs_tri {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x-y| ≤ (x+y)/800 + 200*tri x y := by
  by_cases h : x+y = 0
  · have d : x-y = 0 := by linarith
    simp [tri, h, d]
  · unfold tri
    rw [abs_le]
    have hxy : 0 < x+y := by positivity
    constructor
    · field_simp
      nlinarith only [sq_nonneg ((x+y)+400*(x-y))]
    · field_simp
      nlinarith only [sq_nonneg ((x+y)-400*(x-y))]

/-- The two common-split laws and the two crossed laws have the same product.
The pointwise estimate includes a linear term that disappears on summation. -/
private theorem splice_mixed {p q m n : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (h : p*q=m*n) :
    |m-p| + |m-q| ≤
    (p+q+m+n)/800 + 401*(m+n-(p+q)) + 602*tri p q := by
  have A : |m-p| + |m-q| ≤ |p-q| + |m-n| + |m+n-(p+q)| := by
    rcases le_total m p with hmp|hmp <;> rcases le_total m q with hmq|hmq
    · rw [abs_of_nonpos (sub_nonpos.mpr hmp),abs_of_nonpos (sub_nonpos.mpr hmq)]
      linarith only [abs_nonneg (p-q),neg_le_abs (m-n),neg_le_abs (m+n-(p+q))]
    · rw [abs_of_nonpos (sub_nonpos.mpr hmp),abs_of_nonneg (sub_nonneg.mpr hmq)]
      linarith only [le_abs_self (p-q),abs_nonneg (m-n),abs_nonneg (m+n-(p+q))]
    · rw [abs_of_nonneg (sub_nonneg.mpr hmp),abs_of_nonpos (sub_nonpos.mpr hmq)]
      linarith only [neg_le_abs (p-q),abs_nonneg (m-n),abs_nonneg (m+n-(p+q))]
    · rw [abs_of_nonneg (sub_nonneg.mpr hmp),abs_of_nonneg (sub_nonneg.mpr hmq)]
      linarith only [abs_nonneg (p-q),le_abs_self (m-n),le_abs_self (m+n-(p+q))]
  have B : |m+n-(p+q)| ≤ (m+n-(p+q)) + 2 * tri p q := by
    have ht : 0 ≤ tri p q := by unfold tri; positivity
    rw [abs_le]
    constructor
    · rcases le_total (p+q) (m+n) with hl|hl
      · linarith
      have aux : (p+q)-(m+n) ≤ tri p q := by
        rcases (add_nonneg hp hq).eq_or_lt with h0|h0
        · linarith
        apply (le_div_iff₀ h0).2
        nlinarith only [mul_le_mul_of_nonneg_right hl (add_nonneg hm hn), sq_nonneg (m-n),h]
      linarith
    · linarith
  have C : tri m n ≤ 2*(m+n-(p+q)) + 2*tri p q := by
    have H : 0 ≤ tri p q := by unfold tri; positivity
    have H' : tri m n ≤ m+n := by
      rcases (add_nonneg hm hn).eq_or_lt with h0|h0
      · simp [tri,← h0]
      apply (div_le_iff₀ h0).2
      nlinarith
    rcases (add_nonneg hp hq).eq_or_lt with h0|h0
    · linarith
    rcases (add_nonneg hm hn).eq_or_lt with h1|h1
    · have eq : p*q = 0 := by
        have : m = 0 := by linarith
        simp [h,this]
      have aux : p+q ≤ tri p q := (le_div_iff₀ h0).2 (by nlinarith only [eq])
      linarith
    unfold tri
    field_simp
    rcases le_total (p+q) (m+n) with hl|hl
    · have hz : 0 ≤ 2*(m+n)-(p+q) := by linarith
      nlinarith only [mul_nonneg (sq_nonneg (p-q)) hz,
        mul_nonneg h0.le (sq_nonneg (m+n-(p+q))),
        congrArg (fun t : ℝ => t*(p+q)) h]
    · nlinarith only [mul_nonneg (sq_nonneg (m-n)) h0.le,
        mul_nonneg (mul_nonneg hp hq) (sub_nonneg.mpr hl),
        congrArg (fun t : ℝ => t*(p+q)) h]
  linarith only [A,B,C,abs_tri hp hq,abs_tri hm hn]

/-- Transfer the acceptance bound of the common-split protocol at 00 to the
mixed-split protocol at 11. Here p,q are the common-split transcript laws at
00, m,n are the mixed laws in the two directions at 00, a,b are the common
laws at 10 and 01, and r,s,v are mixed at 10, 01, and 11 respectively. -/
theorem splice {Z : Type} [Fintype Z] (p q m n a b r s v : Z → ℝ) (e : Z → Bool)
    (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (hm : ∀ z, 0 ≤ m z) (hn : ∀ z, 0 ≤ n z)
    (hr : ∀ z, 0 ≤ r z) (hs : ∀ z, 0 ≤ s z) (hv : ∀ z, 0 ≤ v z)
    (sp : ∑ z, p z = 1) (sq : ∑ z, q z = 1) (sm : ∑ z, m z = 1) (sn : ∑ z, n z = 1)
    (h1 : ∀ z, p z * q z = m z * n z) (h2 : ∀ z, r z * p z = m z * a z)
    (h3 : ∀ z, s z * q z = m z * b z) (h4 : ∀ z, m z * v z = r z * s z) :
    (∑ z, if e z then p z else 0) ≤ (∑ z, if e z then v z else 0) + 1/100 +
      1000 * (∑ z, tri (p z) (q z)) + ((∑ z, |p z - a z|) + (∑ z, |q z - b z|)) := by
  have hmixed := Finset.sum_le_sum (s := Finset.univ)
    (fun z _ => splice_mixed (hp z) (hq z) (hm z) (hn z) (h1 z))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    div_eq_mul_inv, ← Finset.sum_mul, sp, sq, sm, sn] at hmixed
  have hlocal : ∀ z, (if e z then p z else 0) - (if e z then v z else 0) ≤
      |m z - p z| + |m z - q z| + |p z - a z| + |q z - b z| := by
    intro z
    split
    · exact splice_local (hp z) (hq z) (hm z) (hr z) (hs z) (hv z) (h2 z) (h3 z) (h4 z)
    · rw [sub_zero]
      positivity
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hlocal z)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have htri : 0 ≤ ∑ z, tri (p z) (q z) :=
    Finset.sum_nonneg fun z _ => div_nonneg (sq_nonneg _) (add_nonneg (hp z) (hq z))
  linarith only [hmixed, hsum, htri]

end UAM
