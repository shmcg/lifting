module

public import Lifting.Balanced.PositiveFinite

@[expose] public section

/-! Positive one-coordinate recovery from a contracting orientation mixture. -/
noncomputable section
namespace Balanced.Positive
open Finset Config
open scoped BigOperators
set_option linter.concreteInstances false
variable [cfg : Config]

variable {X Y Ω α β : Type} [Fintype X] [Fintype Y] [Fintype Ω]
  [Nonempty X] [Nonempty Y] [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
  {G : Gadget X Y} {w : Ω → ℝ} {κ : ℝ}

omit [Nonempty α] in
theorem lp_eq_normp (u : α → ℝ) : lp (unif α) u = normp p u := by
  rw [lp, mom, avg_unif]
  rfl

omit [Nonempty α] in
theorem repeated (u : α → X → ℝ) : lp (unif α) (fun x => normp p (u x)) = whole p u := by
  rw [lp, mom, avg_unif]
  unfold whole
  congr 1
  apply expect_congr rfl
  intro x _
  rw [← lp_eq_normp, abs_of_nonneg (lp_nonneg (unif_law _) _), lp_pow (unif_law _),
      mom, avg_unif]

def sideCost (S : Side X Ω w κ) (u : α → X → ℝ) (i : Ω) :=
  penCost (unif α) (fun x => S.m i (u x)) (fun x => S.d i (u x))

theorem side_bound (S : Side X Ω w κ) (hw : ∀ i, 0 ≤ w i)
    (hκ : 0 ≤ κ) (hκ' : a*κ ≤ 1) (hp : 2-p ≤ e)
    (hn : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-a*κ)
    (u : α → X → ℝ) (hu : ∀ x i, 0 ≤ u x i) :
    (∑ i, w i * (sideCost S u i)^2) ≤ (whole p u)^2 := by
  let f (i : Ω) := env (fun x => S.m i (u x)) (fun x => S.d i (u x))
  have hdom (x : α) : (∑ i, w i * (f i x)^2) ≤ normp p (u x) ^ 2 := by
    have ha := a_pos
    refine le_trans (le_of_eq ?_) ((S.energy (u x) a (hu x) a_one).trans
      (finite_bound (mul_nonneg ha.le hκ) hκ' hn (u x) (hu x)))
    apply sum_congr rfl
    intro i _
    unfold f env
    rw [Real.sq_sqrt (by positivity)]
  rw [← repeated]
  refine le_trans (sum_le_sum fun i _ => ?_)
    (mixed (unif_law α) w hw f (fun x => normp p (u x)) hdom)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (penCost_nn (unif_law _) _ _) (penCost_le hp (unif_law _) _ _
      (fun x => S.dom i _ (hu x))) _) (hw i)

/-- Splitting the orientation mixture only uses its two sides. The gadget
enters when identifying the mixture with the conditional expectation. -/
theorem split_mixture (U : Side X Ω w κ) (V : Side Y Ω w κ) (hw : ∀ i, 0 ≤ w i)
    (hκ : 0 ≤ κ) (hκ' : a*κ ≤ 1) (hp : 2-p ≤ e)
    (hX : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-a*κ)
    (hY : (2-p)*((Fintype.card Y:ℝ)+2) ≤ 1-a*κ)
    (u : α → X → ℝ) (v : β → Y → ℝ) (hu : ∀ x i, 0 ≤ u x i) (hv : ∀ y j, 0 ≤ v y j) :
    Nonempty (LiteralSplit gain (normp p) (normp p)
      (fun b x y => ∑ i, w i * (U.m i (u x) * V.m i (v y) + sgn b * U.d i (u x) * V.d i (v y)))
      (whole p u * whole p v)) := by
  let A := sideCost U u
  let B := sideCost V v
  have hα := unif_law α
  have hβ := unif_law β
  let L (i : Ω) := Classical.choice (pair_split hα hβ
    (fun x => U.m i (u x)) (fun x => U.d i (u x))
    (fun y => V.m i (v y)) (fun y => V.d i (v y))
    (fun x => U.dom i _ (hu x)) (fun y => V.dom i _ (hv y)))
  refine ⟨⟨Ω × Slot, inferInstance, fun j => tag j.2,
    fun j => w j.1 * (L j.1).w j.2, fun j => (L j.1).A j.2,
    fun j => (L j.1).B j.2, fun j => mul_nonneg (hw j.1) ((L j.1).hw j.2),
    fun j => (L j.1).hA j.2, fun j => (L j.1).hB j.2, ?_, ?_⟩⟩
  · intro b x y
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    have hh := (L i).eq b x y
    rw [hh, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · intro b
    have hwu : 0 ≤ whole p u := by rw [← repeated]; exact lp_nonneg hα _
    have hwv : 0 ≤ whole p v := by rw [← repeated]; exact lp_nonneg hβ _
    have ha : (∑ i, w i * (A i)^2) ≤ (whole p u)^2 :=
      side_bound U hw hκ hκ' hp hX u hu
    have hb : (∑ i, w i * (B i)^2) ≤ (whole p v)^2 :=
      side_bound V hw hκ hκ' hp hY v hv
    have hcs := weighted_cs w A B hw
    refine le_trans ?_ (hcs.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hwu,ha⟩)
      (Real.sqrt_le_iff.mpr ⟨hwv,hb⟩) (Real.sqrt_nonneg _) hwu))
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro i _
    have hcost := (L i).cost b
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hcost.trans
      (le_of_eq (show _ = A i * B i by unfold A B sideCost penCost; ring))) (hw i))
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [lp_eq_normp]
    ring

theorem step_fixed (P : Pairing G Ω κ) (hκ : 0 ≤ κ) (hκ' : a*κ ≤ 1) (hp : 2-p ≤ e)
    (hX : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-a*κ)
    (hY : (2-p)*((Fintype.card Y:ℝ)+2) ≤ 1-a*κ) : Step G gain p := by
  intro α β _ _ _ _ u v hu hv
  obtain ⟨D⟩ := split_mixture P.A P.B P.nn hκ hκ' hp hX hY u v hu hv
  refine ⟨⟨D.I,D.fin,D.a,D.w,D.A,D.B,D.hw,D.hA,D.hB,?_,D.cost⟩⟩
  intro b x y
  exact (P.eq (u x) (v y) b).trans (D.eq b x y)

omit cfg in
/-- Choose the common exponent for both alphabets, allowing the noise
estimate to impose an additional upper bound on the available slack. -/
theorem choose_config (X Y : Type) [Fintype X] [Fintype Y]
    (hκ : 0 ≤ κ) (hlt : κ < 1) {b : ℝ} (hb : 0 < b) (hsmall : b ≤ (1-κ)/32) :
    ∃ c : Config, letI := c
      2-p ≤ e ∧ b ≤ 1-a*κ ∧
      (2-p)*((Fintype.card X:ℝ)+2) ≤ b ∧ (2-p)*((Fintype.card Y:ℝ)+2) ≤ b := by
  let δ := (1-κ)/32
  have hδ : 0 < δ := by unfold δ; linarith
  have hδ' : δ ≤ 1/10 := by unfold δ; linarith
  change b ≤ δ at hsmall
  let n := (Fintype.card X:ℝ) + Fintype.card Y + 2
  have hx : 0 ≤ (Fintype.card X:ℝ) := by positivity
  have hy : 0 ≤ (Fintype.card Y:ℝ) := by positivity
  have hn : 1 ≤ n := by unfold n; linarith
  have hn' : 0 < n := by linarith
  let t := b / n
  have ht : 0 < t := div_pos hb hn'
  have ht' : t ≤ b := div_le_self hb.le hn
  obtain ⟨N,hN⟩ := exists_nat_gt (32 / δ)
  let inner : Config := ⟨2-t,δ,N,by linarith,by linarith,hδ,hδ',
    ((div_lt_iff₀ hδ).mp hN).le⟩
  have hp : 2-p ≤ e := by change 2-(2-t) ≤ δ; linarith
  have hcap (k : ℝ) (hk : k ≤ n) : (2-p)*k ≤ b := by
    change (2 - (2-t))*k ≤ b
    rw [sub_sub_cancel]
    apply le_trans (mul_le_mul_of_nonneg_left hk ht.le)
    rw [show t = b/n from rfl, div_mul_cancel₀ _ hn'.ne']
  exact ⟨inner,hp,hsmall.trans (config_slack hκ hlt rfl hp),
    hcap _ (by unfold n; linarith), hcap _ (by unfold n; linarith)⟩

omit cfg in
theorem step_of_pairing (hκ : 0 ≤ κ) (hlt : κ < 1) (P : Pairing G Ω κ) :
    ∃ p γ : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ Step G γ p := by
  obtain ⟨c,hp,hs,hx,hy⟩ := choose_config X Y hκ hlt (by linarith) le_rfl
  let := c
  exact ⟨p,gain,p1,p2,gain_gt,step_fixed P hκ (by linarith) hp (hx.trans hs) (hy.trans hs)⟩

end Balanced.Positive
