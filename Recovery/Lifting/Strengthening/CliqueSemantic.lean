import Lifting.Strengthening.CliqueCut
import Lifting.Strengthening.CliqueFarkas
import Lifting.Strengthening.CliqueTradeoff

/-! Identification of the minimum in the tradeoff with the minimum over
ordinary common LPs. The latter have arbitrary free affine equations and
are defined by validity on their whole feasible region, without any
certificate assumption. -/
noncomputable section
namespace CliqueLP
open Finset
open scoped Classical

variable {n m : ℕ} {a : ℝ}

def CommonLP (n : ℕ) (a : ℝ) (m : ℕ) : Prop :=
  ∃ (p e : ℕ) (A : (Fin p → ℝ) →ᵃ[ℝ] (Fin m → ℝ))
    (eqn : (Fin p → ℝ) →ᵃ[ℝ] (Fin e → ℝ))
    (obj : Choice n → ((Fin p → ℝ) →ᵃ[ℝ] ℝ)) (pt : Cut n → Fin p → ℝ),
    (∀ y, eqn (pt y) = 0 ∧ ∀ i, 0 ≤ A (pt y) i) ∧
    (∀ x y, obj x (pt y) = (crossing x y).card) ∧
    ∀ t, eqn t = 0 → (∀ i, 0 ≤ A t i) → ∀ x, obj x t ≤ ↑(n^2 / 4 : ℕ) + a

theorem CommonLP.certify (h : CommonLP n a m) : Nonempty (LP n a m) := by
  obtain ⟨p,e,A,eqn,obj,pt,hpt,hval,hgood⟩ := h
  simp only [← value_eq_edges] at hval
  simp only [← cap_eq_floor] at hgood
  have h₀ : ∃ t, eqn t = 0 ∧ ∀ i, 0 ≤ A t i :=
    ⟨pt (fun _ _ => false),hpt _⟩
  choose w b hw hb he using fun x =>
    farkas A eqn (obj x) (cap n a) h₀ (fun t ht ht' => hgood t ht ht' x)
  refine ⟨{
    dim := m
    row := fun i t => t i
    objective := fun x t => cap n a - (b x + ∑ i, w x i * t i)
    affineRow := ?_
    affineObjective := ?_
    point := fun y => A (pt y)
    feasible := fun i y => (hpt y).2 i
    exactValue := ?_
    weight := w
    constant := b
    weight_nonneg := hw
    constant_nonneg := hb
    certificate := fun x t => by ring }⟩
  · intro i
    refine ⟨0, fun j => if j = i then 1 else 0, ?_⟩
    intro t
    simp
  · intro x
    refine ⟨cap n a - b x, fun i => -w x i, ?_⟩
    intro t
    simp only [neg_mul, sum_neg_distrib]
    ring
  · intro x y
    rw [← he x _ (hpt y).1,hval]
    ring

private def affineCost (b : ℝ) (w : Fin m → ℝ) :
    (Fin m → ℝ) →ᵃ[ℝ] ℝ where
  toFun t := b - ∑ i, w i * t i
  linear := {
    toFun := fun t => -(∑ i, w i * t i)
    map_add' := by
      intro x y
      simp only [Pi.add_apply,mul_add,sum_add_distrib]
      ring
    map_smul' := by
      intro r t
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg, mul_sum]
      congr 1
      exact sum_congr rfl (fun _ _ => by ring) }
  map_vadd' := by
    intro v p
    simp only [vadd_eq_add,Pi.add_apply,mul_add,sum_add_distrib,LinearMap.coe_mk,
      AddHom.coe_mk]
    ring

theorem LP.common (P : LP n a m) : CommonLP n a m := by
  refine ⟨m,0,AffineMap.id ℝ _,0,
    (fun x => affineCost (cap n a - P.constant x) (P.weight x)),
    (fun y i => P.row i (P.point y)),?_,?_,?_⟩
  · intro y
    exact ⟨rfl,fun i => P.feasible i y⟩
  · intro x y
    rw [← value_eq_edges]
    change cap n a - P.constant x - (∑ i, P.weight x i * P.row i (P.point y)) =
      value x y
    linarith [P.certificate x (P.point y),P.exactValue x y]
  · intro t _ ht x
    rw [← cap_eq_floor]
    change cap n a - P.constant x - (∑ i, P.weight x i * t i) ≤ cap n a
    exact (sub_le_self _ (sum_nonneg (fun i _ => mul_nonneg (P.weight_nonneg x i)
      (ht i)))).trans (sub_le_self _ (P.constant_nonneg x))

theorem min_common (n : ℕ) (ha : 0 ≤ a) : IsLeast {m | CommonLP n a m} (L n a) :=
  ⟨(L_attained n ha).some.common, fun _ h => L_le ha (CommonLP.certify h)⟩

/-- Theorem 8.6(ii), with the minimum specified directly by LP feasibility. -/
theorem commonLP_tradeoff :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ (n : ℕ) (a : ℝ), 3 ≤ n → 0 ≤ a →
      IsLeast {m | CommonLP n a m} (L n a) ∧
      b * (Real.log n + (n:ℝ)^2/(n+a)) ≤ Real.log ((L n a:ℝ)+1) ∧
      Real.log ((L n a:ℝ)+1) ≤ B * (Real.log n + (n:ℝ)^2/(n+a)) := by
  obtain ⟨b,B,hb,hB,h⟩ := tradeoff
  exact ⟨b,B,hb,hB, fun n a hn ha => ⟨min_common n ha,h n a hn ha⟩⟩

end CliqueLP
