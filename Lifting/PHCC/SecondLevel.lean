module

public import Lifting.PHCC.Protocols
public import Lifting.PHCC.Query
public import Lifting.PHCC.Threshold

@[expose] public section

/-!
# Maximum coordinate influence

All coordinates have the same change count for a symmetric profile.
Thus average sensitivity is n times the maximum coordinate influence.
The extra factor n is absorbed in the polylogarithmic exponent.
-/

namespace PHCC

open Filter Finset

namespace Influence

/-- Maximum of the actual single-coordinate change counts, normalized by
the size of the Boolean cube. The supremum of an empty family of counts is zero. -/
def maxInfluence (F : ℕ → Bool) (n : ℕ) : ℚ :=
  (((univ : Finset (Fin n)).sup fun i => changes F {i} : ℕ) : ℚ) / 2^n

theorem maxInfluence_zero (F : ℕ → Bool) : maxInfluence F 0 = 0 := by
  simp [maxInfluence]

theorem maxInfluence_nonneg (F : ℕ → Bool) (n : ℕ) : 0 ≤ maxInfluence F n := by
  unfold maxInfluence
  positivity

theorem maxInfluence_eq (F : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    maxInfluence F n = 2 * (layerSum F n 1 : ℚ) / 2^n := by
  have h (i : Fin n) : changes F {i} = 2 * layerSum F n 1 := by
    simpa using changes_eq F {i} (Or.inl (card_singleton i))
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  unfold maxInfluence
  simp_rw [h]
  rw [sup_const hne, Nat.cast_mul, Nat.cast_ofNat]

/-- For a symmetric function the maximum is attained by every coordinate. -/
theorem sensitivity_eq_mul_max (F : ℕ → Bool) (n : ℕ) :
    sensitivity F n 1 = (n:ℚ) * maxInfluence F n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sensitivity]
  apply mul_left_cancel₀ (by positivity : (2:ℚ)^n ≠ 0)
  rw [sensitivity_eq F (Or.inl rfl) hn, maxInfluence_eq F hn]
  field_simp

end Influence

/-- The maximum single-coordinate influence is at most 2^(-n+polylog n). -/
def SmallMaxInfluence (F : ℕ → ℕ → Bool) : Prop :=
  ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop,
    (2:ℚ)^n * Influence.maxInfluence (F n) n ≤ (2:ℚ)^(b n)

theorem smallMaxInfluence_iff (F : ℕ → ℕ → Bool) :
    SmallMaxInfluence F ↔ ShortPeriod F 1 := by
  rw [shortPeriod_iff_sensitivity F (Or.inl rfl)]
  constructor
  · rintro ⟨b, hb, h⟩
    refine ⟨_, PL.base.add hb, ?_⟩
    filter_upwards [h] with n hn
    have hlog : (n:ℚ) ≤ 2^(Nat.log 2 n + 2) := by
      have hnat : n ≤ 2^(Nat.log 2 n + 2) :=
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast hnat
    rw [Influence.sensitivity_eq_mul_max, mul_left_comm, pow_add]
    exact mul_le_mul hlog hn
      (mul_nonneg (by positivity) (Influence.maxInfluence_nonneg _ _)) (by positivity)
  · rintro ⟨b, hb, h⟩
    refine ⟨b, hb, ?_⟩
    filter_upwards [h, eventually_ge_atTop 1] with n hn hpos
    rw [Influence.sensitivity_eq_mul_max, mul_left_comm] at hn
    exact (le_mul_of_one_le_left
      (mul_nonneg (by positivity) (Influence.maxInfluence_nonneg _ _))
      (by exact_mod_cast hpos : (1:ℚ) ≤ n)).trans hn

end PHCC

/-!
# Binary logarithms in the influence criterion

For n ≥ 4, the shifted discrete logarithm lies between the real binary
logarithm and its square. This suffices to compare all fixed powers.
-/

namespace PHCC
open Filter

private theorem log_sandwich {n : ℕ} (hn : 4 ≤ n) :
    Real.logb 2 (n:ℝ) ≤ ((Nat.log 2 n + 2 : ℕ) : ℝ) ∧
    ((Nat.log 2 n + 2 : ℕ) : ℝ) ≤ (Real.logb 2 (n:ℝ))^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlow : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 (n:ℝ) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) hn').mpr
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have htwo : (2:ℝ) ≤ Real.logb 2 (n:ℝ) := by
    have h : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    exact (show (2:ℝ) ≤ Nat.log 2 n by exact_mod_cast h).trans hlow
  constructor
  · apply (Real.logb_le_iff_le_rpow (by norm_num) hn').mpr
    rw [Real.rpow_natCast]
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (show (Nat.log 2 n).succ ≤ Nat.log 2 n + 2 by omega))
    exact_mod_cast h
  · push_cast
    nlinarith

private theorem scaled_iff_real (x : ℚ) (n b : ℕ) :
    (2:ℚ)^n * x ≤ (2:ℚ)^b ↔ (x:ℝ) ≤ (2:ℝ)^(-(n:ℝ)+(b:ℝ)) := by
  rw [add_comm, ← sub_eq_add_neg, Real.rpow_sub (by norm_num : (0:ℝ) < 2),
    Real.rpow_natCast, Real.rpow_natCast, le_div_iff₀ (by positivity), mul_comm (x:ℝ)]
  norm_cast

/-- The discrete scaled bound equals the real-exponential criterion with
a fixed power of the ordinary binary logarithm. -/
theorem small_iff_real (F : ℕ → ℕ → Bool) :
    SmallMaxInfluence F ↔ ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      (Influence.maxInfluence (F n) n : ℝ) ≤
        (2:ℝ) ^ (-(n:ℝ) + (Real.logb 2 (n:ℝ)) ^ C) := by
  constructor
  · rintro ⟨b,⟨k,hk⟩,hb⟩
    refine ⟨2*k,?_⟩
    filter_upwards [hk,hb,eventually_ge_atTop 4] with n hk' hb' hn
    apply ((scaled_iff_real _ _ _).mp hb').trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply add_le_add_right
    rw [pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (log_sandwich hn).2 k)
    exact_mod_cast hk'
  · rintro ⟨C,hC⟩
    refine ⟨_,PL.base.pow C,?_⟩
    filter_upwards [hC,eventually_ge_atTop 4] with n h hn
    apply (scaled_iff_real _ _ _).mpr
    apply h.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply add_le_add_right
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast (by omega : 1 ≤ n))) (log_sandwich hn).1 C

/-- Strictly larger than every fixed logarithmic-power threshold,
eventually for each such power. -/
def LargeMaxInfluence (F : ℕ → ℕ → Bool) : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop, (2:ℝ) ^ (-(n:ℝ) + (Real.logb 2 (n:ℝ)) ^ C) <
    (Influence.maxInfluence (F n) n : ℝ)

theorem large_not_small {F : ℕ → ℕ → Bool} (h : LargeMaxInfluence F) :
    ¬ SmallMaxInfluence F := by
  intro hs
  obtain ⟨C,hC⟩ := (small_iff_real F).mp hs
  obtain ⟨n,hl,hu⟩ := ((h C).and hC).exists
  exact hl.not_ge hu

end PHCC

/-!
# Corollary 3. Maximum influence and the second level

The threshold protocol, including its quantitative bound, is unconditional.
The use of tensor geometry is isolated in the converse from PH membership.
-/
namespace PHCC
open Filter

/-- Ask the u positive thresholds at each end. A certificate has at most
u slots. Each slot needs a coordinate and a bit naming one player, or a
distinguished blank value. -/
theorem threshold_batch {n u : ℕ} (F : ℕ → Bool) (hc : Central F n u 1) :
    BatchNPAt (2*u) (u*(Nat.log 2 n+2)) (Lift Bool.and F n) := by
  obtain ⟨W,hW,A,B,hw,ha⟩ := threshold_queries n u
  obtain ⟨D,hd⟩ := threshold_decoder F hc
  refine ⟨Bool × Fin u,W,inferInstance,hW,A,B,answers u n,D,by simp,?_,ha,hd⟩
  rw [Nat.mul_comm u,Nat.pow_mul]
  apply hw.trans
  apply Nat.pow_le_pow_left
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [Nat.pow_succ]
  omega

/-- The maximum number of bits in either of the two message blocks. -/
def levelTwoCost (n u : ℕ) := (2*u+1)*(u*(Nat.log 2 n+2)+1)

/-- The two protocols are valid even for the empty input or zero trim. -/
theorem threshold_protocols {n u : ℕ} (F : ℕ → Bool) (hc : Central F n u 1) :
    Sigma2At (levelTwoCost n u) (Lift Bool.and F n) ∧
    Sigma2At (levelTwoCost n u) (fun x y => !(Lift Bool.and F n x y)) := by
  have h := threshold_batch F hc
  exact ⟨h.sigma2,h.complement.sigma2⟩

/-- An explicit O(u² log(2n)) bound on each message for positive trim. -/
theorem levelTwoCost_le (n u : ℕ) (hu : 1 ≤ u) :
    levelTwoCost n u ≤ 9*u^2*(Nat.log 2 n+1) := by
  have h : u*(Nat.log 2 n+2)+1 ≤ 3*u*(Nat.log 2 n+1) := by
    nlinarith [Nat.zero_le (u * Nat.log 2 n)]
  apply (Nat.mul_le_mul (by omega : 2*u+1 ≤ 3*u) h).trans
  exact le_of_eq (by ring)

/-- In either protocol, two final local membership bits suffice after
the two quantified blocks. -/
theorem threshold_verifiers {n u : ℕ} (F : ℕ → Bool) (hc : Central F n u 1) :
    PartitionVerifierAt (levelTwoCost n u) (levelTwoCost n u) 2 (Lift Bool.and F n) ∧
    PartitionVerifierAt (levelTwoCost n u) (levelTwoCost n u) 2
      (fun x y => !(Lift Bool.and F n x y)) := by
  obtain ⟨hp,hn⟩ := threshold_protocols F hc
  exact ⟨hp.to_partition,hn.to_partition⟩

theorem central_parallel {F : ℕ → ℕ → Bool} (h : ShortPeriod F 1) :
    intersection F ∈ ParallelNPcc := by
  obtain ⟨u,hu,hc⟩ := h
  exact ⟨_,_,(PL.const 2).mul hu,hu.mul PL.base,
    hc.mono fun n hn => threshold_batch (F n) hn⟩

/-- The upper-bound direction requires no geometric premise. -/
theorem small_influence_second {F : ℕ → ℕ → Bool} (h : SmallMaxInfluence F) :
    intersection F ∈ Sigma2cc ∩ Pi2cc :=
  parallel_subset_second (central_parallel ((smallMaxInfluence_iff F).mp h))

/-- The parallel query formulation is equivalent to PH on these lifts. -/
theorem parallel_intersection_iff (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    intersection F ∈ ParallelNPcc ↔ intersection F ∈ PHcc :=
  ⟨fun h => sigma2_subset_ph (parallel_subset_second h).1,
   fun h => central_parallel ((intersection_iff geo2 geo3 F).mp h)⟩

/-- A member of either second-level class already belongs to PH. On
symmetric intersections PH supplies protocols for both the function
and its complement. -/
theorem second_level_iff (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    intersection F ∈ Sigma2cc ∩ Pi2cc ↔ intersection F ∈ PHcc :=
  ⟨fun h => sigma2_subset_ph h.1,
   fun h => parallel_subset_second ((parallel_intersection_iff geo2 geo3 F).mpr h)⟩

/-- The precise real-valued small-influence condition is an eventual
inequality for one fixed power of the binary logarithm. -/
theorem maximum_influence_iff (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    (∃ C : ℕ, ∀ᶠ n : ℕ in atTop, (Influence.maxInfluence (F n) n : ℝ) ≤
      (2:ℝ)^(-(n:ℝ)+(Real.logb 2 (n:ℝ))^C)) ↔ intersection F ∈ PHcc :=
  (small_iff_real F).symm.trans
    ((smallMaxInfluence_iff F).trans (intersection_iff geo2 geo3 F).symm)

/-- The high-influence clause of Corollary 3. -/
theorem large_influence_outside_ph (geo2 : Geometry 2) (geo3 : Geometry 3)
    {F : ℕ → ℕ → Bool} (h : LargeMaxInfluence F) : intersection F ∉ PHcc :=
  fun hph => large_not_small h ((smallMaxInfluence_iff F).mpr ((intersection_iff geo2 geo3 F).mp hph))

/-- The eventual lower bound is stronger than exclusion of a circuit family.
Keep F at precisely those lengths with a small circuit, setting the remaining
profiles to zero. This gives a family in PH. Its small-influence bound
rules out every sufficiently large retained length. -/
theorem large_influence_escapes_every_depth (geo2 : Geometry 2) (geo3 : Geometry 3)
    {F : ℕ → ℕ → Bool} (h : LargeMaxInfluence F) (d : ℕ) (b : ℕ → ℕ) (hb : PL b) :
    ∀ᶠ n in atTop, ¬ RC 0 (2^(b n)) d (intersection F n) := by
  classical
  let easy (n : ℕ) := RC 0 (2^(b n)) d (intersection F n)
  let G (n : ℕ) := if easy n then F n else fun _ => false
  have hG : intersection G ∈ PHcc := by
    refine ⟨d,b,hb,Eventually.of_forall fun n => ?_⟩
    change RC 0 (2^(b n)) d (Lift Bool.and (G n) n)
    by_cases he : easy n
    · rw [show G n = F n from ite_eq_left he]
      exact he
    · rw [show G n = fun _ => false from ite_eq_right he]
      exact RC.rect d (fun _ => false) (fun _ => false)
  obtain ⟨C,hC⟩ := (maximum_influence_iff geo2 geo3 G).mpr hG
  filter_upwards [hC,h C] with n hsmall hlarge
  intro he
  rw [show G n = F n from ite_eq_left (show easy n from he)] at hsmall
  exact hlarge.not_ge hsmall

/-- Corollary 3 as printed. The first three conjuncts give the adjacent
equivalences in the display. The fourth is the strict high-influence clause. -/
theorem corollary_3 (geo2 : Geometry 2) (geo3 : Geometry 3)
    (F : ℕ → ℕ → Bool) :
    ((∃ C : ℕ, ∀ᶠ n : ℕ in atTop, (Influence.maxInfluence (F n) n : ℝ) ≤
        (2:ℝ)^(-(n:ℝ)+(Real.logb 2 (n:ℝ))^C)) ↔ PolyQuery 0 F) ∧
    (PolyQuery 0 F ↔ intersection F ∈ Sigma2cc ∩ Pi2cc) ∧
    (intersection F ∈ Sigma2cc ∩ Pi2cc ↔ intersection F ∈ PHcc) ∧
    ((∀ C : ℕ, ∀ᶠ n : ℕ in atTop, (2:ℝ)^(-(n:ℝ)+(Real.logb 2 (n:ℝ))^C) <
        (Influence.maxInfluence (F n) n : ℝ)) → intersection F ∉ PHcc) := by
  have hordinary : PolyQuery 0 F ↔ intersection F ∈ PHcc := query_ph_lifting geo2 geo3
  have hsecond := second_level_iff geo2 geo3 F
  exact ⟨(maximum_influence_iff geo2 geo3 F).trans hordinary.symm,
    hordinary.trans hsecond.symm,hsecond,large_influence_outside_ph geo2 geo3⟩

end PHCC
