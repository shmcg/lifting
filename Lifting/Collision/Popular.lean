/-
Global and local popularity thresholds for compatible rectangle families.
-/
module
public import Lifting.Collision.Packing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity

/-!
# Popular labels

For each label set, expose its globally frequent labels and its frequent labels after
fixing one position. The reservoir estimate then bounds events on which every position
sees at most one of the k+1 labels. The exposed sets work for all such events at once.
-/

public section
namespace Collision
open Finset
open scoped BigOperators
noncomputable section

namespace Popularity

variable {X B : Type} [Fintype X] [Fintype B] [DecidableEq B]

private def heavy (T : ℕ) (V : X → Finset B) : Finset B :=
  univ.filter fun b => 1 / (T : ℝ) ≤ (𝔼 x, if b ∈ V x then (1 : ℝ) else 0)

private theorem card_heavy [Nonempty X] {T n : ℕ} (ht : 0 < T)
    (V : X → Finset B) (hV : ∀ x, (V x).card ≤ n) :
    (heavy T V).card ≤ n * T := by
  let S := heavy T V
  have hbound (x : X) : (∑ b ∈ S, if b ∈ V x then (1 : ℝ) else 0) ≤ (n : ℝ) := by
    rw [sum_boole]
    exact_mod_cast (card_le_card (show S.filter (fun b => b ∈ V x) ⊆ V x
      from fun _ h => (mem_filter.mp h).2)).trans (hV x)
  have h : (S.card : ℝ) / T ≤ n := by
    calc
      _ = ∑ _b ∈ S, 1 / (T : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ b ∈ S, 𝔼 x, if b ∈ V x then (1 : ℝ) else 0 :=
        sum_le_sum fun _ hb => (mem_filter.mp hb).2
      _ ≤ (n : ℝ) := by
        rw [← expect_sum_comm]
        exact expect_le univ_nonempty fun x _ => hbound x
  have hp : 0 < (T : ℝ) := by exact_mod_cast ht
  exact_mod_cast (div_le_iff₀ hp).mp h

private theorem rare_prob (T : ℕ) (V : X → Finset B) (g : X → Option B)
    (hg : ∀ x b, g x = some b → b ∈ V x ∧ b ∉ heavy T V) (b : B) :
    (𝔼 x, if g x = some b then (1 : ℝ) else 0) ≤ 1 / (T : ℝ) := by
  by_cases hb : b ∈ heavy T V
  · have he (x : X) : g x ≠ some b := fun h => (hg x b h).2 hb
    simp only [ite_eq_right (he _), expect_const_zero]
    positivity
  · have hs : (𝔼 x, if b ∈ V x then (1 : ℝ) else 0) < 1 / (T : ℝ) :=
      lt_of_not_ge (fun h => hb (mem_filter.mpr ⟨mem_univ _, h⟩))
    refine le_trans (expect_le_expect ?_) hs.le
    intro x _
    by_cases hf : g x = some b
    · simp [hf, (hg x b hf).1]
    · simp only [ite_eq_right hf]; split <;> simp

end Popularity
open Popularity

open scoped Classical

/-- Globally and locally frequent labels force a density bound for every compatible event. -/
theorem popular {U B : Type} [Fintype U] [Nonempty U] [Fintype B] [DecidableEq B]
    {k t Q : ℕ} [NeZero t] (hk : 0 < k) (E : (Fin k → U) → Finset B)
    (hE : ∀ e, (E e).card ≤ k+1)
    (hq : ∀ w : Fin k → Fin t → U, ∃ S : Finset B, S.card ≤ Q ∧
      ∀ i : Fin k → Fin t, E (fun a => w a (i a)) ⊆ S)
    (hnum : (Q : ℝ) * (1 / (t : ℝ)^2 + k * (1 / (t : ℝ)) / t + (k : ℝ)^2 / (t : ℝ)^2)
      ≤ (((8 * k : ℝ)⁻¹)^k)^2) :
    ∃ G : Finset B, ∃ L : U → Finset B,
      G.card ≤ (k+1)*t^2 ∧ (∀ i, (L i).card ≤ k*(k+1)*t) ∧
      ∀ P : (Fin k → U) → Prop, (∀ e, P e → (E e).card = k+1 ∧
        ∀ j, (E e ∩ (G ∪ L (e j))).card ≤ 1) →
        (𝔼 e, if P e then (1 : ℝ) else 0) ≤ ((8*k : ℝ)⁻¹)^k := by
  let G := heavy (t^2) E
  let D (u : U) (j : Fin k) := heavy t (fun e => E (Function.update e j u))
  let L (u : U) := univ.biUnion (D u)
  have ht := Nat.pos_of_ne_zero (NeZero.ne t)
  refine ⟨G, L, card_heavy (pow_pos ht _) E hE, ?_, ?_⟩
  · intro i
    have h := card_biUnion_le_card_mul univ (D i) ((k+1)*t) fun j _ =>
      card_heavy ht _ (fun _ => hE _)
    simpa only [card_univ, Fintype.card_fin, Nat.mul_assoc] using h
  intro P hP
  have hrare (e : Fin k → U) (he : P e) :
      ∃ b ∈ E e, b ∉ G ∧ ∀ j, b ∉ L (e j) := by
    let W (j : Fin k) := E e ∩ (G ∪ L (e j))
    have hc : (univ.biUnion W).card ≤ k := by
      simpa using card_biUnion_le_card_mul univ W 1 fun j _ => (hP e he).2 j
    obtain ⟨b,hb,hn⟩ := not_subset.mp (show ¬ E e ⊆ univ.biUnion W from by
      intro h
      have hle := (card_le_card h).trans hc
      rw [(hP e he).1] at hle
      exact (Nat.not_succ_le_self _) hle)
    have hnot (j : Fin k) : b ∉ G ∪ L (e j) :=
      fun h => hn (mem_biUnion.mpr ⟨j,mem_univ _,mem_inter.mpr ⟨hb,h⟩⟩)
    exact ⟨b, hb, fun h => hnot ⟨0,hk⟩ (mem_union_left _ h),
       fun j h => hnot j (mem_union_right _ h)⟩
  let f (e : Fin k → U) : Option B := if h : P e then some (hrare e h).choose else none
  have hf (e : Fin k → U) (b : B) (h : f e = some b) :
      b ∈ E e ∧ b ∉ G ∧ ∀ j, b ∉ L (e j) := by
    unfold f at h
    split at h
    · rename_i he
      rw [← Option.some.inj h]
      exact (hrare e he).choose_spec
    · contradiction
  have hg (b : B) : (𝔼 e, if f e = some b then (1 : ℝ) else 0) ≤ 1 / (t : ℝ)^2 := by
    simpa only [Nat.cast_pow] using
      rare_prob (t^2) E f (fun e b h => ⟨(hf e b h).1,(hf e b h).2.1⟩) b
  have hl (a : Fin k) (u : U) (b : B) :
      (𝔼 e, if f (Function.update e a u) = some b then (1 : ℝ) else 0) ≤ 1 / (t : ℝ) := by
    refine rare_prob t (fun e => E (Function.update e a u)) (fun e => f (Function.update e a u)) ?_ b
    intro e c h
    have he := hf (Function.update e a u) c h
    refine ⟨he.1, fun h' => ?_⟩
    have hs := he.2.2 a
    rw [Function.update_self] at hs
    exact hs (mem_biUnion.mpr ⟨a,mem_univ _,h'⟩)
  have hpack : (𝔼 e, if f e = none then (0 : ℝ) else 1)^2 ≤
      (Q : ℝ) * (1 / (t : ℝ)^2 + k * (1 / (t : ℝ)) / t + (k : ℝ)^2 / (t : ℝ)^2) := by
    refine packing (t := t) f (by positivity) (by positivity) (by positivity) hg hl ?_
    intro w
    obtain ⟨s,hs,hw⟩ := hq w
    exact ⟨s,by exact_mod_cast hs, fun i b h => hw i (hf _ _ h).1⟩
  apply le_of_sq_le_sq _ (by positivity)
  refine le_trans (le_of_eq ?_) (hpack.trans hnum)
  congr 1
  refine expect_congr rfl fun e _ => ?_
  by_cases h : P e <;> simp [f, h]

end
end Collision
