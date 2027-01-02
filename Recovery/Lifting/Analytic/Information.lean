import Lifting.Analytic.InfoMean
import Lifting.Analytic.Pointwise
import Lifting.Arbitrary.Recovery

/-! Pointwise information lifting for public and private coins (Theorem 7.8).
The randomized tree has the prescribed output probabilities simultaneously
on every word. Only its cost bound depends on the reference fiber. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Arbitrary Real Finset
open scoped BigOperators Classical
variable {n k : ℕ} {X Y A : Type} [Fintype X] [Fintype Y]
  {G : Gadget X Y} {γ p : ℝ}

omit [Fintype X] [Fintype Y] in
lemma lookup (f : X → Y → Bool) (s : Finset X) :
    Computes X Y (fun x y => if x ∈ s then f x y else false) (s.card + 1) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Computes.stop (X := X) (Y := Y) false 1)
  | @insert a s ha ih =>
    let r := fun (x : X) (_ : Y) => decide (x = a)
    let F := fun (b : Bool) x y => if b then f a y else if x ∈ s then f x y else false
    have h : ∀ b, Computes X Y (F b) (s.card+1) := by
      intro b
      cases b
      · exact ih
      · change Computes X Y (fun _ y => f a y) _
        exact .node (fun _ y => f a y) (.inr ⟨f a,fun _ _ => rfl⟩)
          (fun b _ _ => b) (fun b => .stop b s.card)
    rw [card_insert_of_notMem ha]
    convert Computes.node r (.inl ⟨fun x => decide (x = a),fun _ _ => rfl⟩) F h using 1
    funext x y
    by_cases hx : x = a <;> simp [r,F,hx]

omit [Fintype Y] in
/-- There is always a finite deterministic budget for the gadget. -/
theorem finite_budget (G : Gadget X Y) : Computes X Y G.g (Fintype.card X + 1) := by
  simpa using lookup G.g univ

/-- The exact sampler version, with the public transcript as an allowed label.
Information on the right is in bits. No promise is required for the equality
of the laws on every fiber. -/
theorem sample_every_fiber [Fintype A] (hg : 1 < γ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hr : PositiveRecovery G γ p) {z : Word n} {P : A → Mat X Y n} {c : ℝ}
    (H : Runs G z A (fun _ _ => 1) P (c * log 2)) :
    ∃ q, Reads z A (fun w a => profile G (P a) w) q ∧ 2 * (log γ / log 2) * q ≤ c := by
  obtain ⟨x,y,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  obtain ⟨q,hq,he⟩ := transcript_sampler H (meanWidth hg hp hp2 hr)
  exact ⟨q,hq,by rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (log_pos (by norm_num))]; exact he⟩

theorem information_of_recovery [Regular G] [Fintype A] [Nonempty A]
    (hg : 1 < γ) (hp : 1 < p) (hp2 : p ≤ 2) (hr : PositiveRecovery G γ p)
    (hb : Computes X Y G.g k) (R : Search n A) {ε : ℝ} (hε : 0 ≤ ε) (z : Word n) :
    2 * (log γ / log 2) * Q R ε z ≤ IC G R ε z ∧ IC G R ε z ≤ k * Q R ε z := by
  obtain ⟨x,y,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  exact costs (meanWidth hg hp hp2 hr) hg hb R hε z

/-- Theorem 7.8. A single γ works at every length, error, relation and
reference word. The upper bound accepts any deterministic bit protocol. -/
theorem pointwise_information (hg : Combinatorial G) :
    ∃ γ : ℝ, 1 < γ ∧ ∀ {n k : ℕ} {A : Type} [Fintype A] [Nonempty A],
      Computes X Y G.g k → ∀ (R : Search n A) (ε : ℝ), 0 ≤ ε → ∀ z : Word n,
        2 * (log γ / log 2) * Q R ε z ≤ IC G R ε z ∧ IC G R ε z ≤ k * Q R ε z := by
  obtain ⟨x,y,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  let : Regular G := ((good_iff_combinatorial G).mpr hg).1
  obtain ⟨p,γ,hp,hp',hγ,hr⟩ := (positive_iff G).mpr hg
  exact ⟨γ,hγ,fun hb R _ hε z => information_of_recovery hγ hp hp'.le hr hb R hε z⟩

end Pointwise
