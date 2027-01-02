module

public import Lifting.PHCC.Amplification
public import Lifting.PHCC.TailDegree

@[expose] public section

/-!
# Real error parameters and dyadic accuracy

The real-parameter definitions use the original rank and degree budgets.
The rank simulation rounds log rank up and log inverse error down. The
degree construction uses one further bit of accuracy before rounding back.
-/

namespace PHCC

/-- Uniform finite-seed probabilistic rank with pointwise error at most ε.
Each matrix has rank at most b. -/
def PRankEps {X Y : Type} [Fintype X] [Fintype Y] (p : ℕ) [Fact p.Prime]
    (b : ℕ) (ε : ℝ) (f : X → Y → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
    (∀ w, (P w).rank ≤ b) ∧ ∀ x y,
      ((∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1 : ℕ) : ℝ)
        ≤ ε * Fintype.card Ω

/-- Uniform finite-seed probabilistic degree with pointwise error at most ε. -/
def PDegreeEps (p : ℕ) [Fact p.Prime] {n : ℕ} (d : ℕ) (ε : ℝ)
    (f : Bits n → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
    (∀ w, Deg d (P w)) ∧ ∀ x,
      ((∑ w, if P w x = ((f x).toNat : ZMod p) then 0 else 1 : ℕ) : ℝ)
        ≤ ε * Fintype.card Ω

variable {X Y : Type} [Fintype X] [Fintype Y] {p b r k n d : ℕ} [Fact p.Prime]
    {ε : ℝ} {f : X → Y → Bool}

namespace PRankEps

private theorem rank_exponent (b : ℕ) :
    ∃ r : ℕ, b ≤ 2^r ∧ (r:ℝ) ≤ 2 * Real.logb 2 (1+(b:ℝ)) := by
  by_cases hb : b = 0
  · subst b
    exact ⟨0, by decide, by simp⟩
  refine ⟨(Nat.log 2 b).succ, (Nat.lt_pow_succ_log_self (by decide) _).le, ?_⟩
  have h₁ : (1:ℝ) ≤ Real.logb 2 (1+(b:ℝ)) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
    rw [Real.rpow_one]
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast (Nat.pos_of_ne_zero hb)
    linarith
  have h₂ : (Nat.log 2 b : ℝ) ≤ Real.logb 2 (1+(b:ℝ)) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.pow_log_le_self 2 hb).trans (Nat.le_add_left b 1)
  rw [Nat.cast_succ]
  linarith

private theorem round (h : PRankEps p b ε f) (hr : b ≤ 2^r)
    (hε : ε ≤ 1/3) (hk : (2:ℝ)^k * ε ≤ 1) : PRankAt p r k f := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  refine ⟨Ω,hΩ,hne,P,fun w => (hP w).trans hr, ?_⟩
  intro x y
  let c := max 3 (2^k : ℕ)
  have hc : (c:ℝ) * ε ≤ 1 := by
    unfold c
    rcases le_total 3 (2^k : ℕ) with hle | hle
    · rw [max_eq_right hle]
      exact_mod_cast hk
    · rw [max_eq_left hle]
      norm_num
      linarith
  have hbound : (c:ℝ) * (ε * Fintype.card Ω) ≤ Fintype.card Ω := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans_eq (one_mul _)
  have he' := (mul_le_mul_of_nonneg_left (he x y) (Nat.cast_nonneg c)).trans hbound
  exact_mod_cast he'

/-- Round the logarithms in opposite directions. The rounded rank is an
upper bound and the dyadic error still accommodates the given distribution. -/
theorem dyadic (h : PRankEps p b ε f) (hε : 0 < ε) (hε' : ε ≤ 1/3) :
    ∃ r k : ℕ, PRankAt p r k f ∧ 1 ≤ k ∧ 1/(2:ℝ)^(k+1) ≤ ε ∧
      (r:ℝ) ≤ 2 * Real.logb 2 (1+(b:ℝ)) ∧ (k:ℝ) ≤ Real.logb 2 (1/ε) := by
  obtain ⟨r,hr,hr'⟩ := rank_exponent b
  let k := ⌊Real.logb 2 (1/ε)⌋₊
  have h₁ : (1:ℝ) ≤ Real.logb 2 (1/ε) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
    rw [Real.rpow_one, le_div_iff₀ hε]
    linarith
  have hk : (k:ℝ) ≤ Real.logb 2 (1/ε) := Nat.floor_le (by linarith)
  have h₂ : (2:ℝ)^k * ε ≤ 1 := by
    rw [← le_div_iff₀ hε, ← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mp hk
  refine ⟨r,k,h.round hr hε' h₂,Nat.le_floor (by simpa using h₁),?_,hr',hk⟩
  have h₃ : Real.logb 2 (1/ε) < ((k+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    exact Nat.lt_floor_add_one _
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast,
    div_lt_iff₀ hε] at h₃
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h₃.le

theorem third (h : PRankEps p b (1/3) f) :
    ∃ r : ℕ, PRankAt p r 1 f ∧ (r:ℝ) ≤ 2 * Real.logb 2 (1+(b:ℝ)) := by
  obtain ⟨r,hr,hr'⟩ := rank_exponent b
  exact ⟨r,h.round hr le_rfl (by norm_num),hr'⟩

/-- At rank zero every outcome is identically zero. -/
theorem zero (h : PRankEps p 0 ε f) (hε : ε ≤ 1/3) : ∀ x y, f x y = false := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  intro x y
  have hz (w : Ω) : P w x y = 0 := by
    obtain ⟨u,v,huv⟩ := rk_decompose (P w)
    rw [huv]
    exact Finset.sum_eq_zero (fun i _ => False.elim
      (Nat.not_lt_zero i.val (i.isLt.trans_le (hP w))))
  cases hf : f x y with
  | false => rfl
  | true =>
    have he' := he x y
    simp [hf, hz] at he'
    have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have hlt := mul_lt_mul_of_pos_right (show ε < 1 by linarith) hc
    linarith

end PRankEps

theorem PDegreeAt.of_dyadic {g : Bits n → Bool} (h : PDegreeAt p d (k+1) g)
    (hε : 1/(2:ℝ)^(k+1) ≤ ε) : PDegreeEps p d ε g := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  refine ⟨Ω,hΩ,hne,P,hP,?_⟩
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (Fintype.card Ω)))
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast he x

end PHCC

/-!
# Zero matrices and deterministic degree witnesses

A gadget depending on both parties realizes every weight from zero to n.
If its lift vanishes, each strided subprofile is constant. A subprofile
starting beyond the original length has no input bits and takes the one
value at its starting index.
-/

namespace PHCC

/-- Every weight is attainable, even with Bob using just one symbol. -/
theorem DependsOnBoth.realize_weight {X Y : Type} {g : X → Y → Bool}
    (hg : DependsOnBoth g) {n k : ℕ} (hk : k ≤ n) :
    ∃ (a : Fin n → X) (b : Fin n → Y), gadgetWeight g a b = k := by
  obtain ⟨x,x',y,hxy⟩ := hg.1
  let u : Bool → X := fun z => if g x y = z then x else x'
  have hu : ∀ z, g (u z) y = z := by
    intro z
    unfold u
    split
    · assumption
    · rename_i hne
      exact (show ∀ v w z : Bool, v ≠ w → v ≠ z → w = z from by decide) _ _ _ hxy hne
  let e : (Fin k ⊕ Fin (n-k)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  refine ⟨fun i => Sum.elim (fun _ => u true) (fun _ => u false) (e.symm i),
    fun _ => y, ?_⟩
  unfold gadgetWeight
  rw [← e.sum_comp]
  simp [Fintype.sum_sum_type, hu]

/-- Vanishing of the lift forces degree zero on each strided subprofile. -/
theorem zero_profile (p : ℕ) [Fact p.Prime] {X Y : Type} {g : X → Y → Bool}
    {F : ℕ → Bool} {n : ℕ} (hg : DependsOnBoth g)
    (h : ∀ x y, Lift g F n x y = false) (i s : ℕ) (hs : 0 < s) :
    Deg 0 (fun x : Bits ((n-i)/s) =>
      ((F (i+s*(∑ j, (x j).toNat))).toNat : ZMod p)) := by
  have hzero (w : ℕ) (hw : w ≤ n) : F w = false := by
    obtain ⟨a,b,he⟩ := hg.realize_weight hw
    exact he ▸ (show F (gadgetWeight g a b) = false from h a b)
  convert Deg.const (n := (n-i)/s) ((F i).toNat : ZMod p) using 1
  funext x
  have hwt : (∑ j, (x j).toNat) ≤ (n-i)/s := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => Bool.toNat_le (x j))
  have hbound := (Nat.le_div_iff_mul_le hs).mp hwt
  rw [Nat.mul_comm] at hbound
  by_cases hi : i ≤ n
  · rw [hzero _ (by omega), hzero i hi]
  · have hz : s * (∑ j, (x j).toNat) = 0 := by omega
    rw [hz, Nat.add_zero]

/-- A deterministic polynomial is a distribution with a single seed and no errors. -/
theorem Deg.toEps {p n d : ℕ} [Fact p.Prime] {ε : ℝ} {f : Bits n → Bool}
    (h : Deg d (fun x => ((f x).toNat : ZMod p))) (hε : 0 ≤ ε) : PDegreeEps p d ε f := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ x => ((f x).toNat : ZMod p),
    fun _ => h, ?_⟩
  intro x
  simpa using hε

end PHCC
