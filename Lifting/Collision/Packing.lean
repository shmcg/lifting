/-
A packing estimate for partially labeled tuples, by independent sampling.
-/
module
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Sparse labels in small samples

In each of the k positions draw t independent samples. Count the labeled tuples in the
resulting product in two ways. If there are at most Q distinct labels, Cauchy--Schwarz
bounds the square of the labeled fraction by Q times the probability that two tuples
carry the same nonempty label. For the latter probability, separate pairs of index tuples
that agree in zero, one, or two or more positions. This avoids explicit designs.
-/

public section
open Finset
open scoped BigOperators
noncomputable section

namespace Collision
namespace Reservoir

variable {U B : Type} [Fintype U] [Nonempty U] [DecidableEq B] {k t : ℕ}

private def pick (i : Fin k → Fin t) (z : Fin k → Fin t → U) : Fin k → U :=
  fun a => z a (i a)

private def replace (i : Fin k → Fin t) (z : Fin k → Fin t → U) (x : Fin k → U) :
    Fin k → Fin t → U := fun a => Function.update (z a) (i a) (x a)

omit [Fintype U] [Nonempty U] in
private theorem pick_replace (i : Fin k → Fin t) (z : Fin k → Fin t → U) (x : Fin k → U) :
    pick i (replace i z x) = x := by
  funext a
  simp [pick, replace]

/-- Replace one entry in every row with a fresh independent sample. -/
private theorem resample (i : Fin k → Fin t) (F : (Fin k → Fin t → U) → ℝ) :
    (𝔼 z, F z) = 𝔼 x : Fin k → U, 𝔼 z, F (replace i z x) := by
  let swap : (Fin k → U) × (Fin k → Fin t → U) → (Fin k → U) × (Fin k → Fin t → U) :=
    fun p => (pick i p.2, replace i p.2 p.1)
  have hi : Function.Involutive swap := by
    rintro ⟨x,z⟩
    exact Prod.ext (pick_replace i z x) (by
      change replace i (replace i z x) (pick i z) = z
      funext a
      simp [replace, pick])
  let e := hi.toPerm swap
  calc
    _ = 𝔼 p : (Fin k → U) × (Fin k → Fin t → U), F p.2 := by
      rw [← univ_product_univ, expect_product]
      simp
    _ = 𝔼 p : (Fin k → U) × (Fin k → Fin t → U), F (replace i p.2 p.1) :=
      (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by rw [← univ_product_univ, expect_product]

private theorem pick_uniform (i : Fin k → Fin t) (F : (Fin k → U) → ℝ) :
    (𝔼 z, F (pick i z)) = 𝔼 x, F x := by
  rw [resample i]
  simp only [pick_replace, Fintype.expect_const]

private def hit (b : B) (x : Option B) : ℝ := if x = some b then 1 else 0

private def same (x y : Option B) : ℝ :=
  match x with
  | none => 0
  | some b => hit b y

private theorem same_le (x y : Option B) : same x y ≤ 1 := by
  cases x
  · exact zero_le_one
  · simp only [same, hit]
    split <;> simp

private theorem same_bound {A : Type} [Fintype A]
    (x : Option B) (F : A → Option B) {d : ℝ} (hd : 0 ≤ d)
    (hb : ∀ b, (𝔼 u, hit b (F u)) ≤ d) : (𝔼 u, same x (F u)) ≤ d := by
  cases x with
  | none => simpa [same] using hd
  | some b => exact hb b

private def pairProb (f : (Fin k → U) → Option B) (i j : Fin k → Fin t) : ℝ :=
  𝔼 z, same (f (pick i z)) (f (pick j z))

private theorem noOverlap (f : (Fin k → U) → Option B) {α : ℝ} (hα : 0 ≤ α)
    (hg : ∀ b, (𝔼 x, hit b (f x)) ≤ α) (i j : Fin k → Fin t)
    (h : ∀ a, i a ≠ j a) : pairProb f i j ≤ α := by
  have he (z : Fin k → Fin t → U) (x : Fin k → U) : pick j (replace i z x) = pick j z := by
    funext a
    exact Function.update_of_ne (h a).symm _ _
  unfold pairProb
  rw [resample i]
  simp only [pick_replace, he]
  refine expect_le univ_nonempty fun x _ => same_bound _ _ hα ?_
  intro b
  rw [pick_uniform j (fun y => hit b (f y))]
  exact hg b

private theorem oneOverlap (f : (Fin k → U) → Option B) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ a u b, (𝔼 x, hit b (f (Function.update x a u))) ≤ β)
    (i j : Fin k → Fin t) (a : Fin k) (ha : i a = j a)
    (h : ∀ b, i b = j b → b = a) : pairProb f i j ≤ β := by
  have he (z : Fin k → Fin t → U) (x : Fin k → U) :
      pick j (replace i z x) = Function.update (pick j z) a (x a) := by
    funext b
    by_cases e : b = a
    · subst b
      simp [pick, replace, ha]
    · rw [Function.update_of_ne e]
      exact Function.update_of_ne (Ne.symm (mt (h b) e)) _ _
  unfold pairProb
  rw [resample i]
  simp only [pick_replace, he]
  refine expect_le univ_nonempty fun x _ => same_bound _ _ hβ ?_
  intro b
  rw [pick_uniform j (fun y => hit b (f (Function.update y a (x a))))]
  exact hl _ _ _

private def matchAt (i j : Fin k → Fin t) (a : Fin k) : ℝ :=
  if i a = j a then 1 else 0

private def matchTwo (i j : Fin k → Fin t) (a b : Fin k) : ℝ :=
  if b = a then 0 else matchAt i j a * matchAt i j b

private theorem matchAt_nonneg (i j : Fin k → Fin t) (a : Fin k) : 0 ≤ matchAt i j a := by
  unfold matchAt
  split <;> simp

private theorem matchTwo_nonneg (i j : Fin k → Fin t) (a b : Fin k) : 0 ≤ matchTwo i j a b := by
  unfold matchTwo
  split
  · exact le_rfl
  · exact mul_nonneg (matchAt_nonneg _ _ _) (matchAt_nonneg _ _ _)

private theorem pair_bound (f : (Fin k → U) → Option B) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hg : ∀ b, (𝔼 x, hit b (f x)) ≤ α)
    (hl : ∀ a u b, (𝔼 x, hit b (f (Function.update x a u))) ≤ β)
    (i j : Fin k → Fin t) :
    pairProb f i j ≤ α + (∑ a, β * matchAt i j a) + ∑ a, ∑ b, matchTwo i j a b := by
  have hp (a : Fin k) (_ : a ∈ univ) : 0 ≤ β * matchAt i j a :=
    mul_nonneg hβ (matchAt_nonneg _ _ _)
  have hq (a : Fin k) (_ : a ∈ univ) : 0 ≤ ∑ b, matchTwo i j a b :=
    sum_nonneg fun b _ => matchTwo_nonneg _ _ _ _
  by_cases he : ∃ a, i a = j a
  · obtain ⟨a,ha⟩ := he
    by_cases hd : ∃ b, i b = j b ∧ b ≠ a
    · obtain ⟨b,hb,hba⟩ := hd
      have h2 := (single_le_sum (fun c _ => matchTwo_nonneg i j a c) (mem_univ b)).trans
        (single_le_sum hq (mem_univ a))
      simp only [matchTwo, hba, ite_false, matchAt, ha, hb, ite_true, mul_one] at h2
      exact (expect_le univ_nonempty fun z _ => same_le _ _).trans
        (h2.trans (le_add_of_nonneg_left (add_nonneg hα (sum_nonneg hp))))
    · have h1 := single_le_sum hp (mem_univ a)
      rw [matchAt, ite_eq_left ha, mul_one] at h1
      exact (oneOverlap f hβ hl i j a ha (fun b hb => by_contra fun hn => hd ⟨b,hb,hn⟩)).trans
        (h1.trans ((le_add_of_nonneg_left hα).trans (le_add_of_nonneg_right (sum_nonneg hq))))
  · exact (noOverlap f hα hg i j (fun a h => he ⟨a,h⟩)).trans
      ((le_add_of_nonneg_right (sum_nonneg hp)).trans (le_add_of_nonneg_right (sum_nonneg hq)))

private theorem choice_prob (u : Fin t) : (𝔼 v : Fin t, if u = v then (1 : ℝ) else 0) = 1 / (t : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  simp

variable [NeZero t]

private theorem matchAt_prob (i : Fin k → Fin t) (a : Fin k) :
    (𝔼 j, matchAt i j a) = 1 / (t : ℝ) := by
  rw [← Fintype.expect_expect_update (fun j => matchAt i j a) a]
  simp only [matchAt, Function.update_self, choice_prob, Fintype.expect_const]

private theorem matchTwo_prob (i : Fin k → Fin t) (a b : Fin k) :
    (𝔼 j, matchTwo i j a b) ≤ 1 / (t : ℝ)^2 := by
  by_cases e : b = a
  · simp only [matchTwo, ite_eq_left e, expect_const_zero]
    exact div_nonneg zero_le_one (sq_nonneg _)
  simp only [matchTwo, ite_eq_right e, matchAt]
  rw [Fintype.expect_apply_pair (fun u v => (if i a = u then (1 : ℝ) else 0) *
    (if i b = v then (1 : ℝ) else 0)) (Ne.symm e)]
  simp only [← mul_expect, choice_prob, ← expect_mul]
  apply le_of_eq
  ring

private theorem pair_mean (f : (Fin k → U) → Option B) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hg : ∀ b, (𝔼 x, hit b (f x)) ≤ α)
    (hl : ∀ a u b, (𝔼 x, hit b (f (Function.update x a u))) ≤ β)
    (i : Fin k → Fin t) :
    (𝔼 j, pairProb f i j) ≤ α + k * β / t + (k : ℝ)^2 / (t : ℝ)^2 := by
  refine (expect_le_expect (fun j _ => pair_bound f hα hβ hg hl i j)).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, expect_sum_comm,
    ← mul_expect, matchAt_prob]
  calc
    _ ≤ α + (∑ _a : Fin k, β * (1 / (t : ℝ))) + ∑ _a : Fin k, ∑ _b : Fin k, 1 / (t : ℝ)^2 :=
      add_le_add_right (sum_le_sum fun a _ => sum_le_sum fun b _ => matchTwo_prob i a b) _
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private def live (x : Option B) : ℝ := if x = none then 0 else 1

private theorem sum_hit (s : Finset B) (x : Option B) (h : ∀ b, x = some b → b ∈ s) :
    (∑ b ∈ s, hit b x) = live x := by
  cases x with
  | none => simp [live, hit]
  | some b => simp [live, hit, h b rfl]

private theorem sum_hit_hit (s : Finset B) (x y : Option B) (h : ∀ b, x = some b → b ∈ s) :
    (∑ b ∈ s, hit b x * hit b y) = same x y := by
  cases x with
  | none => simp [same, hit]
  | some b =>
    rw [sum_eq_single_of_mem b (h b rfl)]
    · simp [same, hit]
    · intro b' _ hne
      simp [hit, Ne.symm hne]

private theorem sq_mass {I : Type} [Fintype I] (g : I → Option B) (s : Finset B)
    (h : ∀ i b, g i = some b → b ∈ s) {Q : ℝ} (hs : (s.card : ℝ) ≤ Q) :
    (𝔼 i, live (g i))^2 ≤ Q * 𝔼 i, 𝔼 j, same (g i) (g j) := by
  let q (b : B) := 𝔼 i, hit b (g i)
  have h1 : (𝔼 i, live (g i)) = ∑ b ∈ s, q b := by
    unfold q
    rw [← expect_sum_comm]
    exact expect_congr rfl fun i _ => (sum_hit s _ (h i)).symm
  have h2 : (𝔼 i, 𝔼 j, same (g i) (g j)) = ∑ b ∈ s, q b ^ 2 := by
    unfold q
    simp only [sq, expect_mul_expect]
    rw [← expect_sum_comm]
    refine expect_congr rfl fun i _ => ?_
    rw [← expect_sum_comm]
    exact expect_congr rfl fun j _ => (sum_hit_hit s _ _ (h i)).symm
  rw [h1, h2]
  have hh := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) q
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hs (sum_nonneg fun _ _ => sq_nonneg _))

end Reservoir

open Reservoir
/-- A second moment bound for the density of surviving tuples.
The first two bounds are uniform estimates for the probability of assigning a given label
on the full product and with a specified value in one position. The last hypothesis
bounds the number of labels realized in each product of k lists of t elements. -/
theorem packing {U B : Type} [Fintype U] [Nonempty U] [Fintype B] [DecidableEq B]
    {k t : ℕ} [NeZero t] (f : (Fin k → U) → Option B) {α β Q : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hQ : 0 ≤ Q)
    (hg : ∀ b, (𝔼 x, if f x = some b then (1 : ℝ) else 0) ≤ α)
    (hl : ∀ a u b, (𝔼 x, if f (Function.update x a u) = some b then (1 : ℝ) else 0) ≤ β)
    (hq : ∀ z : Fin k → Fin t → U, ∃ s : Finset B, (s.card : ℝ) ≤ Q ∧
          ∀ (i : Fin k → Fin t) b, f (fun a => z a (i a)) = some b → b ∈ s) :
    (𝔼 x, if f x = none then (0 : ℝ) else 1)^2 ≤
      Q * (α + k * β / t + (k : ℝ)^2 / (t : ℝ)^2) := by
  let Y (z : Fin k → Fin t → U) (i : Fin k → Fin t) := f (pick i z)
  let D (z : Fin k → Fin t → U) := 𝔼 i, live (Y z i)
  have hmass : (𝔼 x, live (f x)) = 𝔼 z, D z := by
    unfold D Y
    rw [expect_comm]
    simp only [pick_uniform _ (fun x => live (f x)), Fintype.expect_const]
  change (𝔼 x, live (f x))^2 ≤ _
  rw [hmass]
  refine (sq_expect_le_expect_sq univ D).trans ?_
  have point (z : Fin k → Fin t → U) : (D z)^2 ≤ Q * 𝔼 i, 𝔼 j, same (Y z i) (Y z j) := by
    obtain ⟨s,hs,hh⟩ := hq z
    exact sq_mass (Y z) s hh hs
  refine (expect_le_expect fun z _ => point z).trans ?_
  rw [← mul_expect, expect_comm]
  refine mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun i _ => ?_) hQ
  rw [expect_comm]
  exact pair_mean f hα hβ hg hl i

end Collision
