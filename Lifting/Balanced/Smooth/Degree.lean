module

public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace SmoothLift

inductive DegreeLT {i α : Type*} (d : ℕ) : ((i → α) → ℝ) → Prop where
  | zero : DegreeLT d (fun _ => 0)
  | depends (s : Finset i) (hs : s.card < d) (f : (i → α) → ℝ)
      (hf : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y) : DegreeLT d f
  | add {f g : (i → α) → ℝ} (hf : DegreeLT d f) (hg : DegreeLT d g) :
      DegreeLT d (fun x => f x + g x)
  | smul (a : ℝ) {f : (i → α) → ℝ} (hf : DegreeLT d f) :
      DegreeLT d (fun x => a * f x)

theorem DegreeLT.comp {i α β : Type*} {d : ℕ} {f : (i → α) → ℝ}
    (hf : DegreeLT d f) (φ : i → β → α) :
    DegreeLT d (fun x : i → β => f (fun j => φ j (x j))) := by
  induction hf with
  | zero => exact .zero
  | depends s hs f hf =>
    refine .depends s hs _ ?_
    intro x y h
    apply hf
    intro j hj
    exact congrArg (φ j) (h j hj)
  | add _ _ hf hg => exact .add hf hg
  | smul a _ hf => exact .smul a hf

end SmoothLift
