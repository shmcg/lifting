import Lifting.Analytic.SlackMoment

/-! Positivity on all low-degree squares, using only the half-integral moment
matrix. Both arguments of the bilinear form are handled simultaneously. -/
noncomputable section
namespace OddMid
open Finset Balanced Balanced.Swap
open scoped BigOperators Classical
variable {n d : ℕ} {f g : Word n → ℝ}

/-- Polynomial span in the idempotent bit variables. -/
inductive Span (d : ℕ) : (Word n → ℝ) → Prop
| zero : Span d (fun _ => 0)
| atom (s : Mask n) (hs : s.card ≤ d) : Span d (mono s)
| add {f g : Word n → ℝ} : Span d f → Span d g → Span d (fun z => f z + g z)
| scale {f : Word n → ℝ} (c : ℝ) : Span d f → Span d (fun z => c * f z)

lemma Span.step (h : Span d f) (i : Fin n) : Span (d+1) (fun z => mono {i} z * f z) := by
  induction h with
  | zero => simp only [mul_zero]; exact .zero
  | atom s hs =>
    simp only [mono_mul,singleton_union]
    exact .atom _ ((card_insert_le _ _).trans (by omega))
  | add _ _ ih ig => simp only [mul_add]; exact .add ih ig
  | scale a _ ih =>
    simp only [mul_left_comm (mono {i} _) a]
    exact .scale _ ih

lemma span_depends (s : Mask n) (hs : s.card ≤ d) (f : Word n → ℝ)
    (hf : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y) : Span d f := by
  induction s using Finset.induction_on generalizing f d with
  | empty =>
    let w : Word n := fun _ => false
    have e : f = fun z => f w * mono ∅ z := by
      funext z
      simpa [mono] using hf z w (by simp)
    rw [e]
    exact .scale _ (.atom _ (by simp))
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hs
    let F (b : Bool) (z : Word n) := f (fun j => if j = i then b else z j)
    have h (b : Bool) (x y : Word n) (hxy : ∀ j ∈ s, x j = y j) : F b x = F b y := by
      apply hf
      intro j hj
      by_cases hji : j = i
      · simp [hji]
      · rw [ite_eq_right hji,ite_eq_right hji]
        exact hxy j ((mem_insert.mp hj).resolve_left hji)
    have e : f = fun z => F false z + mono {i} z * (F true z + (-1)*F false z) := by
      funext z
      have he : f z = F (z i) z := by
        apply congrArg f
        funext j
        by_cases hji : j = i <;> simp [hji]
      rw [he]; cases hz : z i <;> simp [mono,bit,hz]
    obtain _ | d := d
    · omega
    rw [e]
    exact .add (ih (by omega) _ (h false))
      (Span.step (.add (ih (by omega) _ (h true)) (.scale _ (ih (by omega) _ (h false)))) i)

lemma span_degree (h : DegreeLT (d+1) f) : Span d f := by
  induction h with
  | zero => exact .zero
  | depends s hs f h => exact span_depends s (by omega) f h
  | add _ _ ih ig => exact .add ih ig
  | smul a _ ih => exact .scale _ ih

def Represents (V : Mask n → Mask n → ℝ) (d : ℕ) (f : Word n → ℝ) (v : Mask n → ℝ) :=
  ∀ t : Mask n, t.card ≤ d → eval (fun z => f z * mono t z) = ∑ u, v u * V t u

lemma realize (V : Mask n → Mask n → ℝ)
    (hV : ∀ s t, s.card ≤ d → t.card ≤ d → (∑ u, V s u * V t u) = K s t)
    (h : Span d f) :
    ∃ v, Represents V d f v ∧ ∀ g w, Represents V d g w →
      eval (fun z => f z * g z) = ∑ u, v u * w u := by
  induction h with
  | zero =>
    refine ⟨fun _ => 0, fun t _ => ?_, fun g w _ => ?_⟩ <;> simp [eval]
  | atom s hs =>
    refine ⟨V s, fun t ht => ?_, fun g w hg => ?_⟩
    · simp only [mono_mul, eval_mono, hV s t hs ht, K]
    · simpa only [mul_comm] using hg s hs
  | add _ _ ih ig =>
    obtain ⟨v,hv,av⟩ := ih
    obtain ⟨u,hu,au⟩ := ig
    refine ⟨fun i => v i + u i, fun t ht => ?_, fun g w hg => ?_⟩
    · simp only [add_mul,eval_add,hv t ht,hu t ht,sum_add_distrib]
    · simp only [add_mul,eval_add,av g w hg,au g w hg,sum_add_distrib]
  | scale a _ ih =>
    obtain ⟨v,hv,av⟩ := ih
    refine ⟨fun i => a * v i, fun t ht => ?_, fun g w hg => ?_⟩
    · simp only [mul_assoc,eval_scale,hv t ht,mul_sum]
    · simp only [mul_assoc,eval_scale,av g w hg,mul_sum]

lemma eval_square_nonneg (hn : 4*d ≤ n) (h : DegreeLT (d+1) f) :
    0 ≤ eval (fun z => f z ^ 2) := by
  obtain ⟨V,hV⟩ := middle_gram hn
  obtain ⟨v,hv,av⟩ := realize V hV (span_degree h)
  simp only [sq]
  rw [av f v hv]
  exact sum_nonneg (fun i _ => mul_self_nonneg _)

theorem eval_pos (hn : 4*d ≤ n) (h : SOS (d+1) f) : 0 ≤ eval f := by
  induction h with
  | zero => exact le_of_eq (eval_const 0).symm
  | square hf => exact eval_square_nonneg hn hf
  | add _ _ ih ig => rw [eval_add]; exact add_nonneg ih ig
  | scale ha _ ih => rw [eval_scale]; exact mul_nonneg ha ih

end OddMid
