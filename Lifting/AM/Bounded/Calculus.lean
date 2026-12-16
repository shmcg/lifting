/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.Bounded.Protocol

/-!
# Sequential composition of split-dependent protocols

Each branch may use a different finite alphabet. A prefix of masses
`p` and `q` pays for sensitivity of future messages with one charge at
each endpoint. This makes the total sensitivity additive in the number
of adaptive steps.
-/

@[expose] public section
noncomputable section
namespace UAM.Bounded

variable {I : Type} [Fintype I] {Z : I → Type} [∀ i, Fintype (Z i)]

private lemma log_sigma [Nonempty I] [∀ i, Nonempty (Z i)] {L : ℝ}
    (h : ∀ i, Real.log (Fintype.card (Z i)) ≤ L) :
    Real.log (Fintype.card (Σ i, Z i)) ≤ Real.log (Fintype.card I) + L := by
  have : Nonempty (Σ i, Z i) := ⟨⟨Classical.arbitrary I, Classical.arbitrary _⟩⟩
  rw [Real.log_le_iff_le_exp (show (0:ℝ) < Fintype.card (Σ i, Z i) from Nat.cast_pos.mpr Fintype.card_pos), Real.exp_add,
    Real.exp_log (show (0:ℝ) < Fintype.card I from Nat.cast_pos.mpr Fintype.card_pos), Fintype.card_sigma, Nat.cast_sum]
  have hi (i : I) := (Real.log_le_iff_le_exp (show (0:ℝ) < Fintype.card (Z i) from Nat.cast_pos.mpr Fintype.card_pos)).mp (h i)
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i

private lemma scaled_step (a b : I → ℝ) (A B : ∀ i, Z i → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hsa : ∑ i, a i = 1) (hsb : ∑ i, b i = 1)
    (u v : ℝ) (U V : I → ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h0 : ∑ i, tri (a i) (b i) ≤ u + v)
    (h1 : ∀ i (p q : ℝ), 0 ≤ p → 0 ≤ q →
      ∑ z, tri (p * A i z) (q * B i z) ≤ tri p q + p * U i + q * V i)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∑ z : Σ i, Z i, tri (p * (a z.1 * A z.1 z.2)) (q * (b z.1 * B z.1 z.2))) ≤
      tri p q + p * (4 * u + ∑ i, a i * U i) + q * (4 * v + ∑ i, b i * V i) := by
  rw [Fintype.sum_sigma]
  simp only [← mul_assoc]
  refine le_trans (Finset.sum_le_sum fun i _ => h1 i (p * a i) (q * b i)
    (mul_nonneg hp (ha i)) (mul_nonneg hq (hb i))) ?_
  have hstep := tri_step p q hp hq a b ha hb hsa hsb
  have h2 := mul_le_mul_of_nonneg_left h0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (le_min hp hq))
  have h3 := mul_le_mul_of_nonneg_right (min_le_left p q) hu
  have h4 := mul_le_mul_of_nonneg_right (min_le_right p q) hv
  simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum, ← mul_assoc]
  linarith

private lemma cost_sum {n : ℕ} (a : I → ℝ) (f : Fin n → ℝ) (g : I → Fin n → ℝ)
    {b B : ℝ} (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hf : ∑ t, f t ≤ b) (hg : ∀ i, ∑ t, g i t ≤ B) :
    ∑ t, (4 * f t + ∑ i, a i * g i t) ≤ 4*b + B := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  refine add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num)) ?_
  simp only [← Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hg i) (ha i))).trans ?_
  rw [← Finset.sum_mul, hs, one_mul]


open scoped Classical
variable {n : ℕ} {H : W n → W n → W n → Prop} {R : W n → W n → Prop}
variable {ε B L δ C : ℝ}

private lemma failure_step (k : I → ℝ) (P : ∀ i, Z i → ℝ) (e : ∀ i, Z i → Bool)
    (ok : I → Prop) (hk : ∀ i, 0 ≤ k i) (hs : ∑ i, k i = 1)
    (hp : ∀ i z, 0 ≤ P i z) (ht : ∀ i, ∑ z, P i z = 1)
    (herr : (∑ i, if ok i then 0 else k i) ≤ δ)
    (hε : 0 ≤ ε)
    (h : ∀ i, ok i → (∑ z, if e i z then 0 else P i z) ≤ ε) :
    (∑ z : Σ i, Z i, if e z.1 z.2 then 0 else k z.1 * P z.1 z.2) ≤ ε + δ := by
  have aux (i : I) : (∑ z, if e i z then 0 else k i * P i z) ≤
      k i * ε + (if ok i then 0 else k i) := by
    by_cases hi : ok i
    · rw [ite_eq_left hi, add_zero]
      simpa only [Finset.mul_sum, mul_ite, mul_zero] using
        mul_le_mul_of_nonneg_left (h i hi) (hk i)
    · rw [ite_eq_right hi]
      have hm (z : Z i) : (if e i z then 0 else k i * P i z) ≤ k i * P i z := by
        split
        · exact mul_nonneg (hk _) (hp _ _)
        · exact le_rfl
      refine (Finset.sum_le_sum (fun z _ => hm z)).trans ?_
      rw [← Finset.mul_sum, ht, mul_one]
      exact le_add_of_nonneg_left (mul_nonneg (hk i) hε)
  rw [Fintype.sum_sigma]
  refine (Finset.sum_le_sum (fun i _ => aux i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  exact add_le_add le_rfl herr

/-- Two deterministic bits at the end of a transcript can certify a rectangle. -/
private def bits (f : Bool × Bool) (P : I → ℝ) (z : I × Bool × Bool) :=
  if z.2 = f then P z.1 else 0

private def flag (e : I → Bool) (z : I × Bool × Bool) :=
  e z.1 || (z.2.1 && z.2.2)

private lemma bits_sum (f : Bool × Bool) (P : I → ℝ) :
    (∑ z, bits f P z) = ∑ i, P i := by
  rw [Fintype.sum_prod_type]
  simp [bits]

private lemma bits_tri (f : Bool × Bool) (P Q : I → ℝ) (p q : ℝ) :
    (∑ z, tri (p * bits f P z) (q * bits f Q z)) =
      ∑ i, tri (p * P i) (q * Q i) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single f]
  · simp [bits]
  · intro t _ ht
    simp [bits, ht, tri]
  · simp

private lemma bits_fail (f : Bool × Bool) (P : I → ℝ) (e : I → Bool) :
    (∑ z, if flag e z then 0 else bits f P z) =
      ∑ i, if e i || (f.1 && f.2) then 0 else P i := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single f]
  · simp [bits, flag]
  · intro t _ ht
    simp [bits, ht]
  · simp

private lemma bits_card [Nonempty I] (h : Real.log (Fintype.card I) ≤ L) :
    Real.log (Fintype.card (I × Bool × Bool)) ≤ L+2 := by
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
  linarith


private lemma composeStable
    (k : W n → W n → W n → W n → I → ℝ)
    (P : ∀ i, W n → W n → W n → W n → Z i → ℝ)
    (hp : ∀ d d' x y i, 0 ≤ k d d' x y i)
    (hs : ∀ d d' x y, ∑ i, k d d' x y i = 1)
    (ht : StepStable k C) (hP : ∀ i, Stable (P i) B) :
    Stable (fun d d' x y (z : Σ i, Z i) => k d d' x y z.1 * P z.1 d d' x y z.2)
      (B + 4*C) := by
  intro x y
  obtain ⟨g, hg, hgs, hgt⟩ := ht x y
  choose G h0 h1 h2 using fun i => hP i x y
  refine ⟨fun d t => 4 * g d t + ∑ i, k d d x y i * G i d t, ?_, ?_, ?_⟩
  · intro d t
    exact add_nonneg (mul_nonneg (by norm_num) (hg d t))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp _ _ _ _ i) (h0 i d t))
  · intro d
    rw [add_comm B]
    exact cost_sum _ (g d) (fun i => G i d) (hp d d x y) (hs _ _ _ _) (hgs d)
      (fun i => h1 i d)
  · intro d t p q h₁ h₂
    exact scaled_step _ _ (fun i => P i d d x y)
      (fun i => P i (flip d t) (flip d t) x y) (hp _ _ x y) (hp _ _ x y) (hs _ _ x y)
      (hs _ _ x y) _ _ (fun i => G i d t) (fun i => G i (flip d t) t) (hg d t)
      (hg (flip d t) t) (hgt d t) (fun i => h2 i d t) p q h₁ h₂

/-- Prepend a factorized message. Its bad-event probability and endpoint
budget are paid once, even when different messages have different continuations. -/
theorem prepend [Nonempty I]
    (k : W n → W n → W n → W n → I → ℝ)
    (ok : W n → W n → W n → I → Prop)
    (hp : ∀ d d' x y i, 0 ≤ k d d' x y i)
    (hs : ∀ d d' x y, ∑ i, k d d' x y i = 1)
    (hf : ∃ l r : W n → W n → I → ℝ, ∀ d d' x y i, k d d' x y i = l d x i * r d' y i)
    (ht : StepStable k C)
    (herr : ∀ d x y, H d x y → (∑ i, if ok d x y i then 0 else k d d x y i) ≤ δ)
    (hε : 0 ≤ ε)
    (next : ∀ i, Solves (fun d x y => H d x y ∧ ok d x y i) R ε B L) :
    Solves H R (ε+δ) (B+4*C) (L+Real.log (Fintype.card I)) := by
  unfold Solves at next
  choose Z fi ne P e hP using next
  let : ∀ i, Fintype (Z i) := fi
  let : ∀ i, Nonempty (Z i) := ne
  refine ⟨Σ i, Z i, inferInstance, ⟨⟨Classical.arbitrary I, Classical.arbitrary _⟩⟩,
    fun d d' x y z => k d d' x y z.1 * P z.1 d d' x y z.2,
    fun z => e z.1 z.2, ?_⟩
  constructor
  · intro d d' x y z
    exact mul_nonneg (hp _ _ _ _ _) ((hP z.1).nonneg _ _ _ _ _)
  · intro d d' x y
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum, fun i => (hP i).total d d' x y, mul_one, hs]
  · obtain ⟨a, b, hk⟩ := hf
    choose l r h using fun i => (hP i).factor
    refine ⟨fun d x z => a d x z.1 * l z.1 d x z.2,
      fun d y z => b d y z.1 * r z.1 d y z.2, ?_⟩
    intro d d' x y z
    rw [hk, h]
    ring
  · exact composeStable k P hp hs ht (fun i => (hP i).stable)
  · rw [add_comm L]
    exact log_sigma (Z := Z) (fun i => (hP i).size)
  · intro d d' x y z hxy he
    rw [(hP z.1).sound _ _ x y z.2 hxy he, mul_zero]
  · intro d x y hd
    exact failure_step (k d d x y) (fun i => P i d d x y) e (ok d x y)
      (hp _ _ _ _) (hs _ _ _ _) (fun i => (hP i).nonneg _ _ _ _)
      (fun i => (hP i).total _ _ _ _) (herr d x y hd) hε
      (fun i hi => (hP i).complete _ _ _ ⟨hd, hi⟩)


/-- Check one rectangle by appending two local membership flags.
The flags do not use the splits and contribute zero additional sensitivity. -/
theorem checkRect (a b : W n → Prop)
    (valid : ∀ x y, a x → b y → R x y) (hε : 0 ≤ ε)
    (next : Solves (fun d x y => H d x y ∧ ¬(a x ∧ b y)) R ε B L) :
    Solves H R ε B (L+2) := by
  obtain ⟨T, ft, nt, P, e, spec⟩ := next
  let f : W n → W n → Bool × Bool := fun x y => (decide (a x), decide (b y))
  refine ⟨T × Bool × Bool, inferInstance, inferInstance,
    fun d d' x y => bits (f x y) (P d d' x y), flag e, ?_⟩
  constructor
  · intro d d' x y z
    unfold bits
    exact ite_nonneg (spec.nonneg _ _ _ _ _) le_rfl
  · intro d d' x y
    rw [bits_sum, spec.total]
  · obtain ⟨l, r, hf⟩ := spec.factor
    refine ⟨fun d x z => if z.2.1 = decide (a x) then l d x z.1 else 0,
      fun d y z => if z.2.2 = decide (b y) then r d y z.1 else 0, ?_⟩
    rintro d d' x y ⟨z, i, j⟩
    by_cases hi : i = decide (a x) <;> by_cases hj : j = decide (b y) <;>
      simp [bits, f, hi, hj, hf]
  · intro x y
    obtain ⟨G, hp, hs, ht⟩ := spec.stable x y
    refine ⟨G, hp, hs, ?_⟩
    intro d t p q hp' hq
    rw [bits_tri]
    exact ht d t p q hp' hq
  · exact bits_card spec.size
  · rintro d d' x y ⟨z, g⟩ hxy he
    unfold bits
    split
    · rename_i h
      change g = f x y at h
      subst g
      have hn : ¬(a x ∧ b y) := fun h => hxy (valid x y h.1 h.2)
      simp [flag, f, hn] at he
      exact spec.sound _ _ _ _ _ hxy he
    · rfl
  · intro d x y hd
    rw [bits_fail]
    by_cases h : a x ∧ b y
    · simpa [f, h.1, h.2] using hε
    · simpa [f, h] using spec.complete d x y ⟨hd, h⟩

/-- If completeness is vacuous, the all-rejecting protocol has zero cost. -/
theorem reject (hempty : ∀ d x y, ¬H d x y) : Solves H R 0 0 0 := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ _ _ _ _ => 1, fun _ => false, ?_⟩
  constructor
  · intros; exact zero_le_one
  · intros; simp
  · exact ⟨fun _ _ _ => 1, fun _ _ _ => 1, fun _ _ _ _ _ => (one_mul _).symm⟩
  · intro x y
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, by simp, ?_⟩
    intros
    simp
  · simp
  · simp
  · intro d x y h
    exact (hempty d x y h).elim

end UAM.Bounded

