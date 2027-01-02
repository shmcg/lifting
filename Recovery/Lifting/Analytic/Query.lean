import Lifting.Analytic.InfoDefs

/-!
A finite randomized decision tree, specified by its output law on every input
and its expected number of reads on one designated word. Random nodes allow
arbitrary finite lotteries. All displayed costs are exact.
-/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Finset Real
open scoped BigOperators Classical
variable {n : ℕ} {A : Type}

def atom (a b : A) : ℝ := if a = b then 1 else 0

inductive Reads (z : Word n) (A : Type) : (Word n → A → ℝ) → ℝ → Prop where
  | leaf (a : A) : Reads z A (fun _ => atom a) 0
  | ask (i : Fin n) (F : Bool → Word n → A → ℝ) (q : Bool → ℝ)
      (h : ∀ b, Reads z A (F b) (q b)) :
      Reads z A (fun w => F (w i) w) (1 + q (z i))
  | draw {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
      (hm : ∑ i, p i = 1) (F : I → Word n → A → ℝ) (q : I → ℝ)
      (h : ∀ i, Reads z A (F i) (q i)) :
      Reads z A (fun w a => ∑ i, p i * F i w a) (∑ i, p i * q i)

variable {z : Word n} {F : Word n → A → ℝ} {q : ℝ}

lemma Reads.nonneg (h : Reads z A F q) : 0 ≤ q := by
  induction h with
  | leaf => exact le_rfl
  | ask i F q h ih => exact add_nonneg zero_le_one (ih _)
  | draw p hp hm F q h ih => exact sum_nonneg fun i _ => mul_nonneg (hp i) (ih i)

lemma Reads.inspect (S : Finset (Fin n)) (D : Word n → Word n → A → ℝ)
    (cost : Word n → ℝ) (h : ∀ v, Reads z A (D v) (cost v))
    (u : Word n) :
    Reads z A (fun w => D (fun i => if i ∈ S then w i else u i) w)
      (S.card + cost (fun i => if i ∈ S then z i else u i)) := by
  induction S using Finset.induction_on generalizing u with
  | empty => simpa using h u
  | @insert i S hi ih =>
    have H := Reads.ask (z := z) (A := A) i
      (fun b w => D (fun j => if j ∈ S then w j else if j = i then b else u j) w)
      (fun b => S.card + cost (fun j => if j ∈ S then z j else if j = i then b else u j))
      (fun b => ih (fun j => if j = i then b else u j))
    have he (w : Word n) : (fun j => if j ∈ insert i S then w j else u j) =
        (fun j => if j ∈ S then w j else if j = i then w i else u j) := by
      funext j
      by_cases hji : j = i
      · subst j; simp
      · simp [hji]
    simp only [he,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    convert H using 1
    ring

lemma Reads.all (D : Word n → Word n → A → ℝ) (cost : Word n → ℝ)
    (h : ∀ v, Reads z A (D v) (cost v)) :
    Reads z A (fun w => D w w) (n + cost z) := by
  simpa using Reads.inspect univ D cost h z

lemma Reads.full [Fintype A] (z : Word n) (F : Word n → A → ℝ)
    (hf : ∀ w a, 0 ≤ F w a) (hm : ∀ w, ∑ a, F w a = 1) :
    Reads z A F n := by
  have h (w : Word n) : Reads z A (fun _ => F w) 0 := by
    have H := Reads.draw (z := z) (A := A) (F w) (hf w) (hm w)
      (fun i _ => atom i) (fun _ => 0) Reads.leaf
    simpa [atom, funext_iff] using H
  simpa using Reads.all (fun v _ => F v) (fun _ => 0) h

def support (s : Pattern n) := univ.filter fun i => s i ≠ none

lemma support_card (s : Pattern n) : (support s).card = width s := by
  rw [support, Finset.card_filter, width]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : s i = none <;> simp [hi,width1]

lemma cube_bit (s : Pattern n) (w : Word n) : cube s w = 0 ∨ cube s w = 1 := by
  by_cases h : ∃ i, lit (s i) (w i) = 0
  · obtain ⟨i,hi⟩ := h
    exact .inl (prod_eq_zero (mem_univ i) hi)
  · right
    exact prod_eq_one fun i _ => by
      have h' : lit (s i) (w i) ≠ 0 := fun e => h ⟨i,e⟩
      unfold lit at *
      split <;> simp_all

lemma cube_pos (s : Pattern n) (w : Word n) : 0 ≤ cube s w :=
  prod_nonneg fun _ _ => lit_nn _ _

lemma Reads.test (s : Pattern n) (hz : cube s z = 1) (a : A)
    (h : Reads z A F q) :
    Reads z A (fun w => if cube s w = 1 then atom a else F w) (width s) := by
  have hc (w : Word n) :
      cube s (fun i => if i ∈ support s then w i else z i) = cube s w := by
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : s i = none <;> simp [support,hi,lit]
  have hh (w : Word n) : Reads z A (if cube s w = 1 then (fun _ => atom a) else F)
      (if cube s w = 1 then 0 else q) := by
    split
    · exact .leaf a
    · exact h
  have ht := Reads.inspect (support s) (fun w => if cube s w = 1 then (fun _ => atom a) else F)
    (fun w => if cube s w = 1 then 0 else q) hh z
  simp only [hc,hz,ite_true,add_zero,support_card] at ht
  convert ht using 1
  funext w
  split <;> simp_all

end Pointwise
