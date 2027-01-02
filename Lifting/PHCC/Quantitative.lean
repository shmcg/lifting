module

public import Lifting.PHCC.Measures
public import Lifting.PHCC.Period
public import Lifting.PHCC.ThreeRows

@[expose] public section

/-! Finite quantitative lifting. The binary precision k is rounded down
on input. The degree witness gains one extra bit so that the final error
does not exceed the original error. All constants are uniform over finite
alphabets, gadgets, lengths, profiles, ranks and error parameters. -/

namespace PHCC

/-- Each of the s weight profiles is on its own Boolean cube. -/
def weightSlice (F : ℕ → Bool) (n s i : ℕ) (x : Bits ((n-i)/s)) : Bool :=
  F (i+s*(∑ j, (x j).toNat))

private theorem tail_scale (Z k : ℕ) :
    Nat.sqrt (5*(Z^2*k)*k) ≤ 3*(Z*k) := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  have h := Nat.sqrt_le (5*(Z^2*k)*k)
  rw [sq]
  exact h.trans (by nlinarith [Nat.zero_le ((Z*k)^2)])

/-- Dyadic quantitative lifting with constant depending only on p. -/
theorem dyadic_lifting (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℕ, ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {g : X → Y → Bool} {F : ℕ → Bool} {n s r k : ℕ},
      DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      1 ≤ k → PRankAt p r k (Lift g F n) →
      ∀ i, i < s → PDegreeAt p (C*(r+k)) (k+1) (weightSlice F n s i) := by
  obtain ⟨D,Z₀,L,hZ₀,hper⟩ := quantitative_period p geo
  obtain ⟨A,hA⟩ := choose_scale Z₀ L
  obtain ⟨B,hB⟩ := central_degree p
  refine ⟨B*((3+D)*A+1), ?_⟩
  intro X Y _ _ g F n s r k hg hs hx hk h i hi
  obtain ⟨Z,hz,hr,hZ⟩ := hA r k hk
  obtain ⟨a,ha,hc⟩ := hper hg hs hx hk hz hr h
  have ht : 0 < 5*(Z^2*k) := by have : 0 < Z := by omega
                                positivity
  have hd := hB _ _ k _ _ hk (hc.stride hi (by omega) ht)
  apply hd.mono _ le_rfl
  rw [mul_assoc B]
  apply Nat.mul_le_mul_left
  have le := Nat.mul_le_mul_left (3+D) hZ
  rw [add_mul] at le
  rw [add_mul,one_mul,mul_assoc (3+D)]
  have := tail_scale Z k
  omega

private theorem rank_log_lower {b : ℕ} (h : b ≠ 0) :
    1 ≤ Real.logb 2 (1+(b:ℝ)) := by
  apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
  rw [Real.rpow_one]
  have : (1:ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero h
  linarith

/-- Real accuracy and finite uniform rank witnesses. -/
theorem finite_lifting (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {g : X → Y → Bool} {F : ℕ → Bool} {n s b : ℕ} {ε : ℝ},
      DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      0 < ε → ε ≤ 1/3 → PRankEps p b ε (Lift g F n) →
      ∃ d : ℕ, (d:ℝ) ≤ C * (Real.logb 2 (1+(b:ℝ)) + Real.logb 2 (1/ε)) ∧
        ∀ i, i < s → PDegreeEps p d ε (weightSlice F n s i) := by
  obtain ⟨C,hC⟩ := dyadic_lifting p geo
  refine ⟨2*(C:ℝ)+1,by positivity,?_⟩
  intro X Y _ _ g F n s b ε hg hs hx he he' h
  obtain ⟨r,k,h,hk,hε,hr',hk'⟩ := h.dyadic he he'
  refine ⟨C*(r+k), ?_, fun i hi => (hC hg hs hx hk h i hi).of_dyadic hε⟩
  push_cast
  have hnn := Nat.cast_nonneg (α := ℝ) r
  have hkn := Nat.cast_nonneg (α := ℝ) k
  nlinarith [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α:=ℝ) C),
    mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℝ) C),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (hkn.trans hk')]

/-- Constant error, including the zero-rank case. -/
theorem finite_lifting_third (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {g : X → Y → Bool} {F : ℕ → Bool} {n s b : ℕ},
      DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      PRankEps p b (1/3) (Lift g F n) →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (1+(b:ℝ)) ∧
        ∀ i, i < s → PDegreeEps p d (1/3) (weightSlice F n s i) := by
  obtain ⟨C,hC⟩ := dyadic_lifting p geo
  refine ⟨3*(C:ℝ)+1, by positivity, ?_⟩
  intro X Y _ _ g F n s b hg hs hx h
  by_cases hb : b = 0
  · subst b
    refine ⟨0,by simp,fun i _ => ?_⟩
    exact (zero_profile p hg (h.zero le_rfl) i s (by omega)).toEps (by norm_num)
  obtain ⟨r,h,hr⟩ := h.third
  refine ⟨C*(r+1),?_,fun i hi => (hC hg hs hx (by decide) h i hi).of_dyadic (by norm_num)⟩
  push_cast
  have hl := rank_log_lower hb
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hr hl) (Nat.cast_nonneg (α:=ℝ) C)]

/-- With three rows or columns the log-error term can be dropped at
every accuracy. For sufficiently small errors exact degree suffices. -/
theorem finite_lifting_three (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {g : X → Y → Bool} {F : ℕ → Bool} {n b : ℕ} {ε : ℝ},
      (ThreeRows g ∨ ThreeRows (Function.swap g)) →
      0 < ε → ε ≤ 1/3 → PRankEps p b ε (Lift g F n) →
      ∃ d : ℕ, (d:ℝ) ≤ C * Real.logb 2 (1+(b:ℝ)) ∧
        PDegreeEps p d ε (fun x : Bits n => F (∑ i, (x i).toNat)) := by
  obtain ⟨C,hC⟩ := dyadic_lifting p geo
  refine ⟨11*(C:ℝ)+2,by positivity,?_⟩
  intro X Y _ _ g F n b ε hg he he' h
  have hd := three_depends hg
  by_cases hb : b = 0
  · subst b
    refine ⟨0,by simp,?_⟩
    have hz := zero_profile p hd (h.zero he') 0 1 (by decide)
    rw [show (n-0)/1 = n by omega] at hz
    simp only [one_mul, zero_add] at hz
    exact hz.toEps he.le
  obtain ⟨r,k,h,hk,hε,hr,_⟩ := h.dyadic he he'
  have hl := rank_log_lower hb
  have hnn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (show 0 ≤ Real.logb 2 (1+(b:ℝ)) by linarith)
  by_cases ht : 3*(r+1) ≤ k
  · exact ⟨r,by nlinarith,(h.three_exact hg ht).toEps he.le⟩
  have hx : 1 = 2 ↔ IsXorGadget g := iff_of_false (by decide) (three_not_xor hg)
  have hv := hC hd (.inl rfl) hx hk h 0 (by decide)
  unfold weightSlice at hv
  rw [show (n-0)/1 = n by omega] at hv
  simp only [one_mul,zero_add] at hv
  refine ⟨C*(r+k),?_,hv.of_dyadic hε⟩
  push_cast
  have ht' : (k:ℝ) ≤ 3*(r+1:ℝ) := by exact_mod_cast (le_of_not_ge ht)
  have hsum : (r:ℝ)+k ≤ 11 * Real.logb 2 (1+(b:ℝ)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℝ) C)]

end PHCC

/-! Numerical forms of the quantitative lifting theorems.
Both minima are over real probability weights. The estimated rank can
come from completely nonsymmetric matrices with arbitrary field values
at error positions. -/
namespace PHCC

/-- The maximum over the s strided profiles. For s = 1 this is just
probabilistic degree. For s = 2 it separates the even and odd layers. -/
noncomputable def profileDegree (p : ℕ) [Fact p.Prime] (ε : ℝ) (F : ℕ → Bool) (n s : ℕ) : ℕ :=
  Finset.univ.sup (fun i : Fin s => probabilisticDegree p ε (weightSlice F n s i.val))

private theorem profile_le {p n s d : ℕ} [Fact p.Prime] {ε : ℝ} {F : ℕ → Bool}
    (h : ∀ i, i < s → PDegreeEps p d ε (weightSlice F n s i)) :
    profileDegree p ε F n s ≤ d :=
  Finset.sup_le (fun i _ => (h i.val i.isLt).bound)

theorem profileDegree_one (p : ℕ) [Fact p.Prime] (ε : ℝ) (F : ℕ → Bool) (n : ℕ) :
    profileDegree p ε F n 1 =
      probabilisticDegree p ε (fun z : Bits n => F (∑ i, (z i).toNat)) := by
  have h : profileDegree p ε F n 1 = probabilisticDegree p ε (weightSlice F n 1 0) := by
    unfold profileDegree
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      rw [show i.val = 0 by omega]
    · exact Finset.le_sup (f := fun i : Fin 1 => probabilisticDegree p ε
        (weightSlice F n 1 i.val)) (Finset.mem_univ (0:Fin 1))
  rw [h]
  unfold weightSlice
  rw [show (n-0)/1 = n by omega]
  simp only [one_mul,zero_add]

/-- Variable error. A single constant works for all gadgets, profiles,
input lengths and errors in the stated range. -/
theorem quantitative_lifting (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] {g : X → Y → Bool}
      {s : ℕ}, DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      ∀ (F : ℕ → Bool) (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1/3 →
        (profileDegree p ε F n s : ℝ) ≤ C *
          (Real.logb 2 (1+(probabilisticRank p ε (Lift g F n):ℝ)) + Real.logb 2 (1/ε)) := by
  obtain ⟨C,hC,h⟩ := finite_lifting p geo
  refine ⟨C*5,by positivity,?_⟩
  intro X Y _ _ g s hg hs hx F n ε he he'
  let b := probabilisticRank p ε (Lift g F n)
  obtain ⟨d,hd,hd'⟩ := h hg hs hx he he'
    ((rank_witness p he.le (Lift g F n)).uniform he he')
  have hlog : 0 ≤ Real.logb 2 (1/ε) :=
    Real.logb_nonneg (by norm_num) ((one_le_div he).mpr (by linarith))
  have hpd : (profileDegree p ε F n s : ℝ) ≤ d := by exact_mod_cast profile_le hd'
  apply (hpd.trans hd).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hq := logb_boost b
  unfold b at hq
  linarith

/-- At error one third, the additive log inverse error disappears. -/
theorem quantitative_lifting_third (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] {g : X → Y → Bool}
      {s : ℕ}, DependsOnBoth g → (s = 1 ∨ s = 2) → (s = 2 ↔ IsXorGadget g) →
      ∀ (F : ℕ → Bool) (n : ℕ), (profileDegree p (1/3) F n s : ℝ) ≤
        C * Real.logb 2 (1+(probabilisticRank p (1/3) (Lift g F n):ℝ)) := by
  obtain ⟨C,hC,h⟩ := finite_lifting_third p geo
  refine ⟨C*5,by positivity,?_⟩
  intro X Y _ _ g s hg hs hx F n
  have hw := rank_witness p (by norm_num : (0:ℝ) ≤ 1/3) (Lift g F n)
  obtain ⟨d,hd,hd'⟩ := h hg hs hx (hw.uniform (by norm_num) le_rfl)
  have hpd : (profileDegree p (1/3) F n s : ℝ) ≤ d := by exact_mod_cast profile_le hd'
  apply (hpd.trans hd).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (logb_boost _) hC.le

/-- Three distinct rows or columns remove the log-error term at every accuracy. -/
theorem quantitative_lifting_three (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y] {g : X → Y → Bool},
      (ThreeRows g ∨ ThreeRows (Function.swap g)) →
      ∀ (F : ℕ → Bool) (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1/3 →
        (probabilisticDegree p ε (fun z : Bits n => F (∑ i, (z i).toNat)) : ℝ) ≤
        C * Real.logb 2 (1+(probabilisticRank p ε (Lift g F n):ℝ)) := by
  obtain ⟨C,hC,h⟩ := finite_lifting_three p geo
  refine ⟨C*5,by positivity,?_⟩
  intro X Y _ _ g hg F n ε he he'
  obtain ⟨d,hd,hd'⟩ := h hg he he'
    ((rank_witness p he.le (Lift g F n)).uniform he he')
  have hpd : (probabilisticDegree p ε (fun z : Bits n => F (∑ i, (z i).toNat)) : ℝ) ≤ d :=
    by exact_mod_cast hd'.bound
  apply (hpd.trans hd).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (logb_boost _) hC.le

/-- Theorem 1. Probabilistic degree lifting for intersection. -/
theorem intersection_lifting (p : ℕ) [Fact p.Prime] (geo : Geometry p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℕ → Bool) (n : ℕ),
      (probabilisticDegree p (1/3) (fun z : Bits n => F (∑ i, (z i).toNat)) : ℝ) ≤
      C * Real.logb 2 (1+(probabilisticRank p (1/3)
        (fun x y : Bits n => F (bitOverlap x y)):ℝ)) := by
  obtain ⟨C,hC,h⟩ := quantitative_lifting_third p geo
  refine ⟨C,hC,fun F n => ?_⟩
  rw [←profileDegree_one]
  exact h and_dep (.inl rfl) and_type F n

end PHCC
