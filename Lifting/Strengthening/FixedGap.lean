import Lifting.Strengthening.FixedTransfer

/-!
The external CSP input is the BCK integrality gap. Its conclusion supplies
one signed instance for each sufficiently large n. Pseudoexpectation
linearity is only requested through degree 2d, with products on the cube.
-/
noncomputable section
namespace Arbitrary.Fixed
open Finset
open scoped BigOperators
open Balanced (Word)
open Balanced.Swap (shift shiftEquiv SOS DegreeLT sum_closed)
open Balanced.Positive (Conical)
variable {n k d : ℕ} {I : Word n → ℝ} {c s ε : ℝ}

def density (P : Word k → Bool) : ℝ := 𝔼 z, if P z then (1:ℝ) else 0

/-- A satisfying distribution with uniform singleton and pair marginals. -/
def SupportsPairwiseUniform (P : Word k → Bool) : Prop :=
  ∃ μ : Word k → ℝ, (∀ z, 0 ≤ μ z) ∧ (∑ z, μ z) = 1 ∧
    (∀ z, P z = false → μ z = 0) ∧
    (∀ (i : Fin k) (a : Bool), (∑ z, if z i = a then μ z else 0) = 1/2) ∧
    (∀ (i j : Fin k), i ≠ j → ∀ (a b : Bool),
      (∑ z, if z i = a ∧ z j = b then μ z else 0) = 1/4)

/-- Each constraint occurrence has its own tuple of variables and literal signs. -/
structure Scopes (n k : ℕ) where
  l : ℕ
  scope : Fin (l+1) → Fin k → Fin n
  sign : Fin (l+1) → Word k

namespace Scopes
variable (D : Scopes n k) (P : Word k → Bool)

def term (t : Fin (D.l+1)) (z : Word n) : ℝ :=
  if P (fun i => z (D.scope t i) ^^ D.sign t i) then 1 else 0

def value (z : Word n) : ℝ := 𝔼 t, D.term P t z

def relabel (b : Word n) : Scopes n k where
  l := D.l
  scope := D.scope
  sign t i := b (D.scope t i) ^^ D.sign t i

theorem unchanged (b : Word n) : (D.relabel b).scope = D.scope := rfl


theorem relabel_value (b x : Word n) :
    (D.relabel b).value P x = D.value P (shift x b) := by
  apply expect_congr rfl
  intro t _
  simp only [term, relabel, shift, Bool.xor_assoc]
  rfl

/-- The full set of attainable objective values, hence the optimum, is unchanged. -/
theorem range_relabel (b : Word n) :
    Set.range ((D.relabel b).value P) = Set.range (D.value P) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨shift x b, (D.relabel_value P b x).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨u,hu⟩ := (shiftEquiv b).surjective x
    exact ⟨u, (D.relabel_value P b u).trans (congrArg (D.value P) hu)⟩

def table (x b : Word n) : ℝ := (D.relabel b).value P x

lemma local_term (t : Fin (D.l+1)) : Constraint k (D.term P t) := by
  refine ⟨fun x => ?_, univ.image (D.scope t), ?_, ?_⟩
  · unfold term
    split <;> norm_num
  · exact card_image_le.trans (by simp)
  · intro x y h
    have he (i : Fin k) : x (D.scope t i) = y (D.scope t i) := h _ (mem_image_of_mem _ (mem_univ i))
    simp only [term, he]

theorem instance_value : Instance k (D.value P) :=
  ⟨D.l, D.term P, D.local_term P, rfl⟩

theorem table_slack (c : ℝ) : (fun x b => c - D.table P x b) = slack c (D.value P) := by
  funext x b
  simp only [table, relabel_value, slack]

end Scopes

/-- The value outside the stated domain is irrelevant. The strict degree
cutoff 2*d+1 means ordinary degree at most 2*d. -/
structure PseudoExpectation (I : Word n → ℝ) (d : ℕ) where
  eval : (Word n → ℝ) → ℝ
  add : ∀ {f g : Word n → ℝ}, DegreeLT (2*d+1) f → DegreeLT (2*d+1) g →
    eval (fun z => f z + g z) = eval f + eval g
  smul : ∀ (a : ℝ) {f : Word n → ℝ}, DegreeLT (2*d+1) f →
    eval (fun z => a * f z) = a * eval f
  one : eval (fun _ => 1) = 1
  perfect : eval I = 1
  square : ∀ {f : Word n → ℝ}, DegreeLT (d+1) f → 0 ≤ eval (fun z => f z ^ 2)

/-- Barak–Chan–Kothari gap, the external input for the asymptotic result. -/
def BCK : Prop :=
  ∀ {k : ℕ} (P : Word k → Bool), SupportsPairwiseUniform P →
    ∀ {s : ℝ}, density P < s → s < 1 →
      ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ n ≥ N,
        ∃ (D : Scopes n k) (d : ℕ), (∀ z, D.value P z ≤ s) ∧ γ * n ≤ (d:ℝ) ∧
          Nonempty (PseudoExpectation (D.value P) d)


lemma Instance.degree (h : Instance k I) (hd : k ≤ d) : DegreeLT (d+1) I := by
  obtain ⟨l,F,hF,rfl⟩ := h
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  refine .smul _ (sum_closed _ .zero (fun _ _ => DegreeLT.add) univ F ?_)
  intro t
  obtain ⟨_,S,hS,he⟩ := hF t
  exact .depends S (by omega) _ he

namespace PseudoExpectation
variable (E : PseudoExpectation I d)
include E

lemma nonneg {f : Word n → ℝ} (h : SOS (d+1) f) :
    DegreeLT (2*d+1) f ∧ 0 ≤ E.eval f := by
  induction h with
  | zero =>
    have h := E.smul 0 (f := fun _ => 0) .zero
    simp only [zero_mul] at h
    exact ⟨.zero, h.ge⟩
  | square hf =>
    refine ⟨?_,E.square hf⟩
    simp only [sq]
    exact Sparse.root_mul_degree hf hf
  | add _ _ ih ig =>
    exact ⟨.add ih.1 ig.1, by rw [E.add ih.1 ig.1]; exact add_nonneg ih.2 ig.2⟩
  | scale ha _ ih =>
    exact ⟨.smul _ ih.1, by rw [E.smul _ ih.1]; exact mul_nonneg ha ih.2⟩

theorem gap (hI : Instance k I) (hk : k ≤ d) (hc : c + ε < 1) :
    (¬ Conical d (fun z => c + ε - I z)) ∧ (¬ SOS (d+1) (fun z => c + ε - I z)) := by
  suffices h : ¬ SOS (d+1) (fun z => c + ε - I z) from
    ⟨fun h' => h (conical_sos h'), h⟩
  intro h
  have h₁ : DegreeLT (2*d+1) (fun _ : Word n => (1:ℝ)) :=
    .depends ∅ (by simp) _ (fun _ _ _ => rfl)
  have h₂ := hI.degree (show k ≤ 2*d by omega)
  have he := E.add (h₁.smul (c+ε)) (h₂.smul (-1))
  rw [E.smul _ h₁, E.smul _ h₂, E.one, E.perfect] at he
  simp only [mul_one, neg_one_mul, ← sub_eq_add_neg] at he
  have hn := (E.nonneg h).2
  linarith

end PseudoExpectation
end Arbitrary.Fixed
