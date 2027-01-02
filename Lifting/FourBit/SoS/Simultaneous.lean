module

public import Lifting.FourBit.SoS.Main
public import Lifting.FourBit.SoS.Trace
import all Lifting.Balanced.SOSNormalize

/-! Simultaneous four-bit SoS recovery for one shared Alice factor.
The private import supplies the existing whitening and common-kernel lemmas. -/

@[expose] public section
noncomputable section
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open Matrix Finset
namespace SOSLift
open Gadget
section
variable {ι R J : Type} {d : ℕ} [Fintype R] [Fintype J]

theorem gram_sos (H : Word ι → Matrix J R ℝ)
    (hH : ∀ j k, DegreeLT d (fun z => H z j k)) (B : Mat R) (hB : B.PosSemidef) :
    SOS d (fun z => ((H z)ᴴ * H z * B).trace) := by
  classical
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hB)
  simp only [star_eq_conjTranspose]
  let V := fun z => H z * Dᴴ
  have hg (z) : ((H z)ᴴ * H z * (Dᴴ * D)).trace =
      ∑ i, ∑ j, (V z j i)^2 := by
    rw [Matrix.trace_mul_cycle']
    have eq : D * ((H z)ᴴ * H z * Dᴴ) = (V z)ᴴ * V z := by
      simp [V, Matrix.mul_assoc]
    rw [eq]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  simp_rw [hg]
  apply SOS.sum
  intro i
  apply SOS.sum
  intro j
  apply SOS.square
  simp only [V, Matrix.mul_apply]
  exact sum_closed _ .zero (fun _ _ => DegreeLT.add) univ
    (fun k z => H z j k * Dᴴ k i) (fun k => by
      simp_rw [mul_comm _ (Dᴴ k i)]
      exact .smul _ (hH j k))

variable [Fintype ι] [DecidableEq ι] [DecidableEq R]

omit [Fintype R] [DecidableEq R] in
theorem profile_twist (A : Addr ι → Mat R) (b : Col ι) (z w : Word ι) :
    profile A (twist w b) (shift w z) = profile A b z := by
  simp only [profile, sampleWord_twist]

omit [DecidableEq R] in
theorem profile_trace (A : Addr ι → Mat R) (B : Mat R) (b : Col ι) (z : Word ι) :
    (profile A b z * B).trace = 𝔼 e, (A (sampleWord b z e) * B).trace := by
  simp only [profile, Finset.expect, Matrix.smul_mul, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum]


end

variable {R I : Type} [Fintype R] [DecidableEq R] [Fintype I]

/-- Whiten once against the sum, applying the same congruence to each effect. -/
theorem normalize_PSD_answers {X Y : Type} [Fintype X] [Nonempty X]
    (A : X → Mat R) (B : Y → I → Mat R) {M : ℝ}
    (hA : ∀ x, (A x).PosSemidef) (hB : ∀ b i, (B b i).PosSemidef)
    (hm : ∀ x b, ∑ i, (A x * B b i).trace ≤ M) :
    ∃ (D : X → Mat R) (F : Y → I → Mat R),
      (∀ x, (D x).PosSemidef) ∧ (∀ b i, (F b i).PosSemidef) ∧
      (∀ x, D x ≤ 1) ∧ (∀ b, ∑ i, (F b i).trace ≤ Fintype.card R * M) ∧
      (∀ x b i, (D x * F b i).trace = (A x * B b i).trace) := by
  rcases isEmpty_or_nonempty R with hR | hR
  · exact ⟨A,B,hA,hB,fun _ => le_of_eq (Subsingleton.elim _ _),
      fun _ => by simp [Matrix.trace], fun _ _ _ => rfl⟩
  let S := ∑ x, A x
  have hn : ∀ x ∈ univ, 0 ≤ A x := fun x _ => (hA x).nonneg
  obtain ⟨K,hK,hKK,hSK,hpos⟩ := Balanced.Swap.completion S (Matrix.nonneg_iff_posSemidef.mp (sum_nonneg hn))
  have hAK (x : X) := Balanced.Swap.null_mul (hA x) (single_le_sum hn (mem_univ x)) hSK
  have hKA (x : X) : K * A x = 0 := by
    simpa only [conjTranspose_mul, hK.isHermitian.eq, (hA x).isHermitian.eq,
      conjTranspose_zero] using congrArg Matrix.conjTranspose (hAK x)
  let c : ℝ := (Fintype.card X : ℝ)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let W := fun x => A x + c • K
  let G := fun b i => (1-K) * B b i * (1-K)ᴴ
  have hY (x : X) : (W x).PosSemidef := (hA x).add (hK.smul hc.le)
  have heq (x : X) (b : Y) (i : I) : (W x * G b i).trace = (A x * B b i).trace := by
    unfold W G
    rw [trace_mul_cycle', conjTranspose_sub, conjTranspose_one, hK.isHermitian.eq,
      ← Matrix.mul_assoc (A x + c • K), Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.mul_one, hAK, sub_zero, Matrix.mul_sub, Matrix.mul_one, hKK,
      sub_self, smul_zero, add_zero, ← Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.one_mul, hKA, sub_zero]
  have hpd : ∃ D ∈ convexHull ℝ (Set.range W), D.PosDef := by
    have hsum : ∑ _ : X, c = 1 := by
      simp [c, nsmul_eq_mul, Fintype.card_ne_zero]
    refine ⟨∑ x, c • W x, (convex_convexHull ℝ _).sum_mem (fun _ _ => hc.le)
      hsum (fun x _ => subset_convexHull ℝ _ (Set.mem_range_self x)), ?_⟩
    rw [← Finset.smul_sum]
    unfold W
    rw [sum_add_distrib, ← Finset.sum_smul, hsum, one_smul]
    exact hpos.smul hc
  have hsum (x : X) (b : Y) : (W x * ∑ i, G b i).trace ≤ M := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [heq]
    exact hm x b
  obtain ⟨P,hp,ha,hf⟩ := Balanced.Swap.whiten W (fun b => ∑ i, G b i) hY hsum hpd
  let r : ℝ := Fintype.card R
  have hr : 0 < r := by unfold r; positivity
  refine ⟨fun x => r⁻¹ • (P⁻¹ᴴ * W x * P⁻¹), fun b i => r • (P * G b i * Pᴴ),
    fun x => ((hY x).conjTranspose_mul_mul_same _).smul (inv_nonneg.mpr hr.le),
    fun b i => (((hB b i).mul_mul_conjTranspose_same (1-K)).mul_mul_conjTranspose_same P).smul hr.le,
    ?_, ?_, ?_⟩
  · intro x
    refine Balanced.Swap.psd_le_one
      (((hY x).conjTranspose_mul_mul_same _).smul (inv_nonneg.mpr hr.le)).nonneg ?_
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ hr, mul_one]
    exact ha x
  · intro b
    simp only [trace_smul, smul_eq_mul, ← Finset.mul_sum, ← Matrix.trace_sum,
      ← Matrix.sum_mul]
    exact mul_le_mul_of_nonneg_left (hf b) hr.le
  · intro x b i
    rw [← heq x b i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_right _ _ hp, trace_mul_cycle]
    simp only [← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.nonsing_inv_mul _ hp,
      conjTranspose_one, Matrix.one_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [Fintype R] [DecidableEq R] [Fintype I] in
lemma fiber_product (M : Addr ι → Col ι → ℝ) (z : Word ι) :
    fiber M z = 𝔼 p : Col ι × Word ι, 𝔼 e, M (sampleWord p.1 z e) p.1 := by
  rw [fiber, ← Finset.univ_product_univ, Finset.expect_product]
  simp

/-- The frame depends only on Alice. Sum costs before averaging over the mask. -/
theorem fiber_answers_from_smoothing (A : Addr ι → Mat R) (B : Col ι → I → Mat R)
    {err L : ℝ} (hL : 0 ≤ L) (hA : ∀ x, (A x).PosSemidef)
    (ha : ∀ x, A x ≤ 1) (hB : ∀ b i, (B b i).PosSemidef)
    (hb : ∀ b, ∑ i, (B b i).trace ≤ L) (smooth : Smooth ι R d err) :
    ∃ h : I → Word ι → ℝ, (∀ i, SOS d (h i)) ∧ ∀ z,
      ∑ i, |h i z - fiber (fun x b => (A x * B b i).trace) z| ≤ err * L := by
  obtain ⟨k,H,hH,he⟩ := smooth A hA ha
  let G := fun (p : Col ι × Word ι) z => H (twist p.2 p.1) (shift p.2 z)
  let t := fun i (p : Col ι × Word ι) z => ((G p z)ᴴ * G p z * B p.1 i).trace
  refine ⟨fun i z => 𝔼 p, t i p z, fun i => SOS.avg (f := t i) ?_, ?_⟩
  · intro p
    refine gram_sos (G p) (fun j l => ?_) _ (hB p.1 i)
    exact (hH (twist p.2 p.1) j l).comp (fun a v => (p.2 a ^^ v))
  intro z
  let E := fun p : Col ι × Word ι => ‖profile A p.1 p.2 - (H p.1 p.2)ᴴ * H p.1 p.2‖
  let u := fun i (p : Col ι × Word ι) =>
    t i p z - (profile A p.1 z * B p.1 i).trace
  have bound (p : Col ι × Word ι) (i : I) :
      |u i p| ≤ E (randomize z p) * (B p.1 i).trace := by
    unfold u
    rw [abs_sub_comm]
    change |(profile A p.1 z * B p.1 i).trace - ((G p z)ᴴ * G p z * B p.1 i).trace| ≤
      ‖profile A (twist p.2 p.1) (shift p.2 z) - (G p z)ᴴ * G p z‖ * _
    rw [profile_twist, ← Matrix.trace_sub, ← Matrix.sub_mul]
    exact trace_bound _ _ (hB _ _)
  calc
    _ ≤ ∑ i, 𝔼 p, |u i p| := by
      apply Finset.sum_le_sum
      intro i _
      unfold u
      simp_rw [profile_trace]
      rw [fiber_product, ← Finset.expect_sub_distrib]
      exact Finset.abs_expect_le _ _
    _ = 𝔼 p, ∑ i, |u i p| := (Finset.expect_sum_comm _ _ _).symm
    _ ≤ 𝔼 p, E (randomize z p) * L := by
      apply Finset.expect_le_expect
      intro p _
      apply (Finset.sum_le_sum (fun i _ => bound p i)).trans
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    _ = (𝔼 p, E p) * L := by
      rw [← Finset.expect_mul, Fintype.expect_equiv (randomize z) _ E (fun _ => rfl)]
    _ ≤ _ := mul_le_mul_of_nonneg_right he hL

/-- Uniform pointwise list error with no dependence on the answer alphabet. -/
theorem simultaneous_G4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n r d : ℕ) (J : Type) [Fintype J]
      (A : Addr (Fin n) → Mat (Fin r)) (B : Col (Fin n) → J → Mat (Fin r)) (M : ℝ),
      0 ≤ M → (∀ x, (A x).PosSemidef) → (∀ b i, (B b i).PosSemidef) →
      (∀ x b, ∑ i, (A x * B b i).trace ≤ M) →
      ∃ h : J → Word (Fin n) → ℝ, (∀ i, SOS d (h i)) ∧ ∀ z,
        ∑ i, |h i z - fiber (fun x b => (A x * B b i).trace) z| ≤
          C * (r:ℝ)^2 * Real.exp (-c*d) * M := by
  obtain ⟨c,C,hc,hC,hs⟩ := smoothing_G4
  refine ⟨c,C,hc,hC,?_⟩
  intro n r d J inst A B M hM hA hB hm
  obtain ⟨D,F,hD,hF,hd,hf,ht⟩ := normalize_PSD_answers A B hA hB hm
  obtain ⟨h,h₁,h₂⟩ := fiber_answers_from_smoothing D F
    (by positivity : 0 ≤ (Fintype.card (Fin r):ℝ)*M) hD hd hF hf (hs n r d)
  simp_rw [ht, Fintype.card_fin] at h₂
  exact ⟨h,h₁,fun z => (h₂ z).trans_eq (by ring)⟩


/-! ## Sampling, local validity, and exact correction -/

omit [Fintype ι] [DecidableEq ι] in
lemma SOS.value_nonneg {h : Word ι → ℝ} (hh : SOS d h) (z : Word ι) : 0 ≤ h z := by
  induction hh with
  | zero => exact le_rfl
  | square _ => exact sq_nonneg _
  | add _ _ h₁ h₂ => exact add_nonneg h₁ h₂
  | scale ha _ h => exact mul_nonneg ha h

lemma answer_mass {h p : I → ℝ} {ε : ℝ}
    (hp : ∑ i, p i = 1) (he : ∑ i, |h i - p i| ≤ ε) :
    |(∑ i, h i) - 1| ≤ ε := by
  rw [← hp, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans he

/-- Normalized answers have TV error at most ε. Division is outside the SoS cone. -/
lemma answer_sampling {h p : I → ℝ} {ε : ℝ}
    (hh : ∀ i, 0 ≤ h i) (hp : ∑ i, p i = 1)
    (he : ∑ i, |h i - p i| ≤ ε) (hε : ε < 1) :
    0 < ∑ i, h i ∧ (∑ i, h i / (∑ j, h j)) = 1 ∧
    ∑ i, |h i / (∑ j, h j) - p i| ≤ 2 * ε := by
  have hm := answer_mass hp he
  have hs : 0 < ∑ i, h i := by linarith [(abs_le.mp hm).1]
  have ht : ∑ i, h i / (∑ j, h j) = 1 := by rw [← Finset.sum_div, div_self hs.ne']
  refine ⟨hs,ht,?_⟩
  calc
    _ ≤ ∑ i, (h i / (∑ j, h j) * |(∑ j, h j) - 1| + |h i - p i|) := by
      apply Finset.sum_le_sum
      intro i _
      apply (abs_sub_le _ (h i) _).trans
      refine add_le_add ?_ le_rfl
      have hid : h i - h i / (∑ j, h j) =
          h i / (∑ j, h j) * ((∑ j, h j) - 1) := by
        rw [mul_sub, div_mul_cancel₀ _ hs.ne', mul_one]
      rw [abs_sub_comm, hid, abs_mul, abs_of_nonneg (div_nonneg (hh i) hs.le)]
    _ ≤ 2 * ε := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ht, one_mul]
      linarith

lemma fiber_answers_total (M : I → Addr ι → Col ι → ℝ)
    (hm : ∀ x b, ∑ i, M i x b = 1) (z : Word ι) :
    ∑ i, fiber (M i) z = 1 := by
  simp only [fiber, ← Finset.expect_sum_comm]
  simp [hm]

omit [Fintype I] in
lemma fiber_answers_valid (M : I → Addr ι → Col ι → ℝ) (V : I → Word ι → Prop)
    (hm : ∀ i x b, ¬ V i (word x b) → M i x b = 0) (i : I) (z : Word ι)
    (hz : ¬ V i z) : fiber (M i) z = 0 := by
  have hz' (b : Col ι) (e : Word ι) : M i (sampleWord b z e) b = 0 :=
    hm _ _ _ (by rwa [word_sampleWord])
  simp [fiber,hz']

variable {w : ℕ}

omit [Fintype ι] in
lemma DegreeLT.mul_local {f g : Word ι → ℝ} (hf : DegreeLT d f)
    (s : Finset ι) (hs : s.card ≤ w)
    (hg : ∀ x y, (∀ j ∈ s, x j = y j) → g x = g y) :
    DegreeLT (d+w) (fun z => f z * g z) := by
  induction hf with
  | zero => simpa using (DegreeLT.zero (i := ι) (α := Bool) (d := d+w))
  | depends t ht f hf =>
    refine .depends (t ∪ s) ((Finset.card_union_le _ _).trans_lt (by omega)) _ ?_
    intro x y h
    rw [hf x y (fun j hj => h j (mem_union_left _ hj)),
      hg x y (fun j hj => h j (mem_union_right _ hj))]
  | add _ _ hi hj => simp only [add_mul]; exact .add hi hj
  | smul a _ hi => simp only [mul_assoc]; exact .smul a hi

omit [Fintype ι] in
lemma SOS.mask {f g : Word ι → ℝ} (hf : SOS d f)
    (s : Finset ι) (hs : s.card ≤ w)
    (hg : ∀ x y, (∀ j ∈ s, x j = y j) → g x = g y)
    (hg₂ : ∀ z, g z ^ 2 = g z) :
    SOS (d+w) (fun z => f z * g z) := by
  induction hf with
  | zero => simpa using (SOS.zero (ι := ι) (d := d+w))
  | square hf =>
    have h := SOS.square (DegreeLT.mul_local hf s hs hg)
    simpa only [mul_pow, hg₂] using h
  | add _ _ hi hj => simp only [add_mul]; exact .add hi hj
  | scale ha _ hi => simp only [mul_assoc]; exact .scale ha hi

omit [Fintype ι] in
theorem mask_answers {ε : ℝ} {p h : I → Word ι → ℝ}
    (V : I → Word ι → Prop) [∀ i z, Decidable (V i z)]
    (loc : ∀ i, ∃ s : Finset ι, s.card ≤ w ∧
      ∀ x y, (∀ j ∈ s, x j = y j) → (V i x ↔ V i y))
    (hp : ∀ i z, ¬ V i z → p i z = 0)
    (hh : ∀ i, SOS d (h i)) (he : ∀ z, ∑ i, |h i z - p i z| ≤ ε) :
    ∃ u : I → Word ι → ℝ, (∀ i, SOS (d+w) (u i)) ∧
      (∀ i z, ¬ V i z → u i z = 0) ∧ ∀ z, ∑ i, |u i z - p i z| ≤ ε := by
  refine ⟨fun i z => h i z * (if V i z then 1 else 0), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨s,hs,hl⟩ := loc i
    apply (hh i).mask s hs
    · intro x y heq
      simp only [hl x y heq]
    · intro z
      split <;> norm_num
  · intro i z hz
    simp [hz]
  · intro z
    apply le_trans _ (he z)
    apply Finset.sum_le_sum
    intro i _
    by_cases hv : V i z
    · simp [hv]
    · simp [hv,hp i z hv]


omit [Fintype ι] in
lemma DegreeLT.mul_budget {f g : Word ι → ℝ} (hf : DegreeLT d f) (hg : DegreeLT w g) :
    DegreeLT (d+w) (fun z => f z * g z) := by
  induction hg with
  | zero => simpa using (DegreeLT.zero (i := ι) (α := Bool) (d := d+w))
  | depends s hs _ hg => exact DegreeLT.mul_local hf s hs.le hg
  | add _ _ hi hj => simp only [mul_add]; exact .add hi hj
  | smul a _ hi =>
    simp only [mul_left_comm _ a]
    exact .smul a hi

omit [Fintype ι] in
lemma SOS.mul_budget {f g : Word ι → ℝ} (hf : SOS d f) (hg : SOS w g) :
    SOS (d+w) (fun z => f z * g z) := by
  induction hf with
  | zero => simpa using (SOS.zero (ι := ι) (d := d+w))
  | square hf =>
    induction hg with
    | zero => simpa using (SOS.zero (ι := ι) (d := d+w))
    | square hg => simpa only [mul_pow] using SOS.square (DegreeLT.mul_budget hf hg)
    | add _ _ hi hj => simp only [mul_add]; exact .add hi hj
    | scale ha _ hi =>
      have he (x y a : ℝ) : x * (a * y) = a * (x * y) := mul_left_comm x a y
      exact (by simpa only [he _ _ _] using SOS.scale ha hi)
  | add _ _ hi hj => simp only [add_mul]; exact .add hi hj
  | scale ha _ hi => simp only [mul_assoc]; exact .scale ha hi

omit [Fintype ι] in
/-- Remove supported shifts from a signed partition. The last two hypotheses
are SoS certificates for the total shift and its complement. -/
theorem exact_answer_correction (V : I → Word ι → Prop) (p b : I → Word ι → ℝ)
    (hp : ∀ z, ∑ i, p i z = 1)
    (hv : ∀ i z, ¬ V i z → p i z = 0 ∧ b i z = 0)
    (hs : ∀ i, SOS d (fun z => p i z + b i z)) (hb : ∀ i, SOS d (b i))
    (ht : SOS w (fun z => ∑ i, b i z)) (hc : SOS w (fun z => 1 - ∑ i, b i z)) :
    ∃ u : I → Word ι → ℝ, (∀ i, SOS (d+w) (u i)) ∧
      (∀ i z, ¬ V i z → u i z = 0) ∧ ∀ z, ∑ i, u i z = 1 := by
  refine ⟨fun i z => (p i z + b i z) * (1 - ∑ j, b j z) + b i z * (∑ j, b j z),
    fun i => .add ((hs i).mul_budget hc) ((hb i).mul_budget ht), ?_, ?_⟩
  · intro i z hz
    obtain ⟨h₁,h₂⟩ := hv i z hz
    simp [h₁,h₂]
  · intro z
    rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_add_distrib, hp]
    ring

/-- Geometric repair with a second, exactly normalized list. No positivity
assumption on either input is required for this identity. -/
theorem geometric_repair (p q : I → ℝ) (hq : ∑ i, q i = 1) (k : ℕ) :
    let e := 1 - ∑ i, p i
    ∑ i, (p i * (∑ j ∈ range k, e ^ j) + q i * e ^ k) = 1 := by
  dsimp only
  rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hq, one_mul]
  linarith [geom_sum_mul (1 - ∑ i, p i) k]


/-- Supported, approximately normalized recovery, specialized to total relations
with each answer test depending on at most w bits. -/
theorem local_search_G4 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n r d w : ℕ) (J : Type) [Fintype J]
      (A : Addr (Fin n) → Mat (Fin r)) (B : Col (Fin n) → J → Mat (Fin r))
      (V : J → Word (Fin n) → Prop),
      (∀ x, (A x).PosSemidef) → (∀ b i, (B b i).PosSemidef) →
      (∀ x b, ∑ i, (A x * B b i).trace = 1) →
      (∀ i x b, ¬ V i (word x b) → (A x * B b i).trace = 0) →
      (∀ i, ∃ s : Finset (Fin n), s.card ≤ w ∧
        ∀ x y, (∀ j ∈ s, x j = y j) → (V i x ↔ V i y)) →
      ∃ u : J → Word (Fin n) → ℝ, (∀ i, SOS (d+w) (u i)) ∧
        (∀ i z, ¬ V i z → u i z = 0) ∧ ∀ z,
        (∑ i, |u i z - fiber (fun x b => (A x * B b i).trace) z| ≤
          C * (r:ℝ)^2 * Real.exp (-c*d)) ∧
        |(∑ i, u i z) - 1| ≤ C * (r:ℝ)^2 * Real.exp (-c*d) := by
  classical
  obtain ⟨c,C,hc,hC,hs⟩ := simultaneous_G4
  refine ⟨c,C,hc,hC,?_⟩
  intro n r d w J inst A B V hA hB hm hv loc
  obtain ⟨h,hh,he⟩ := hs n r d J A B 1 zero_le_one hA hB (fun x b => (hm x b).le)
  simp only [mul_one] at he
  let M := fun i x b => (A x * B b i).trace
  obtain ⟨u,hu,hv',he'⟩ :=
    mask_answers V loc (fiber_answers_valid M V hv) hh he
  exact ⟨u,hu,hv',fun z => ⟨he' z,answer_mass (fiber_answers_total M hm z) (he' z)⟩⟩

omit [Fintype ι] in
/-- Complete an undershooting list using any valid SoS partition and an
SoS certificate for the remaining mass. -/
theorem answer_fill (V : I → Word ι → Prop) (h u : I → Word ι → ℝ)
    (hh : ∀ i, SOS (d+w) (h i)) (hu : ∀ i, SOS d (u i))
    (hc : SOS w (fun z => 1 - ∑ i, h i z))
    (hv : ∀ i z, ¬ V i z → h i z = 0 ∧ u i z = 0)
    (ht : ∀ z, ∑ i, u i z = 1) :
    let v := fun i z => h i z + u i z * (1 - ∑ j, h j z)
    (∀ i, SOS (d+w) (v i)) ∧ (∀ i z, ¬ V i z → v i z = 0) ∧
      ∀ z, ∑ i, v i z = 1 := by
  refine ⟨fun i => .add (hh i) ((hu i).mul_budget hc), ?_, ?_⟩
  · intro i z hz
    obtain ⟨h₁,h₂⟩ := hv i z hz
    simp [h₁,h₂]
  · intro z
    dsimp only
    rw [sum_add_distrib, ← Finset.sum_mul, ht]
    ring


/-- Pointwise cost of the supported shift correction, allowing a signed
intermediate list v and a probability target p. -/
theorem correction_list_error (p v b : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hb : ∀ i, 0 ≤ b i) (hc : ∑ i, b i ≤ 1) :
    ∑ i, |(v i + b i) * (1 - ∑ j, b j) + b i * (∑ j, b j) - p i| ≤
      (∑ i, |v i - p i|) + 2 * ∑ i, b i := by
  let B := ∑ i, b i
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => hb i)
  calc
    _ ≤ ∑ i, (|v i - p i| + (b i + B * p i)) := by
      apply Finset.sum_le_sum
      intro i _
      change |(v i + b i) * (1-B) + b i * B - p i| ≤ _
      rw [show (v i + b i) * (1-B) + b i * B - p i =
        (1-B) * (v i - p i) + (b i - B * p i) by ring]
      apply (abs_add_le _ _).trans
      refine add_le_add ?_ ?_
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ 1-B from sub_nonneg.mpr hc)]
        exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hB)
      · simpa only [abs_of_nonneg (hb i), abs_of_nonneg (mul_nonneg hB (hp i))]
          using abs_sub (b i) (B * p i)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ht]
      unfold B
      ring

end SOSLift
