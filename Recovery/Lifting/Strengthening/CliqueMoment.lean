import Lifting.Balanced.PositiveCut
import Lifting.Balanced.SOSBasic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.GroupTheory.Perm.Basic

/-! The exchangeable pseudoexpectation on the cube.  A character supported on
at most 2k bits is evaluated by sampling from a balanced urn of 2k signs. -/
noncomputable section
namespace CliqueLP
open Finset Balanced Balanced.Positive
open scoped BigOperators Classical

variable {n k : ℕ}
abbrev Urn (k : ℕ) := Fin k × Bool

def draw (f : Fin n → Urn k) (σ : Equiv.Perm (Urn k)) : Word n :=
  fun i => (σ (f i)).2

def InjOn (s : Mask n) (f : Fin n → Urn k) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j

lemma exists_tags (hk : 0 < k) (s : Mask n) (hs : s.card ≤ 2*k) :
    ∃ f : Fin n → Urn k, InjOn s f := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card (Urn k) by
      simpa [Urn, mul_comm] using hs)
  refine ⟨fun i => if h : i ∈ s then e ⟨i,h⟩ else (⟨0,hk⟩,false), ?_⟩
  intro i hi j hj he
  simp only [dite_eq_left hi, dite_eq_left hj] at he
  exact congrArg Subtype.val (e.injective he)

def moment (k : ℕ) (s : Mask n) : ℝ :=
  if h : ∃ f : Fin n → Urn k, InjOn s f then
    𝔼 σ, chi s (draw h.choose σ)
  else 0

lemma moment_eq (s : Mask n) (f : Fin n → Urn k) (hf : InjOn s f) :
    moment k s = 𝔼 σ, chi s (draw f σ) := by
  have h : ∃ g : Fin n → Urn k, InjOn s g := ⟨f,hf⟩
  rw [moment, dite_eq_left h]
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : s => f i) (fun i : s => h.choose i)
    (fun i j hij => Subtype.ext (hf _ i.property _ j.property hij))
    (fun i j hij => Subtype.ext (h.choose_spec _ i.property _ j.property hij))
  let e : Equiv.Perm (Equiv.Perm (Urn k)) :=
    ⟨fun σ => π.trans σ, fun σ => π.symm.trans σ,
     by intro σ; apply Equiv.ext; intro x; simp, by intro σ; apply Equiv.ext; intro x; simp⟩
  apply Fintype.expect_equiv e
  intro σ
  refine prod_congr rfl (fun i hi => ?_)
  change sgn (σ (h.choose i)).2 = sgn (σ (π (f i))).2
  rw [show π (f i) = h.choose i from hπ ⟨i,hi⟩]

lemma moment_bound (k : ℕ) (s : Mask n) : |moment k s| ≤ 1 := by
  unfold moment
  split
  · refine (abs_expect_le _ _).trans (expect_le univ_nonempty (fun σ _ => ?_))
    apply le_of_eq
    rw [chi, abs_prod]
    apply prod_eq_one
    intro i _
    simp [sgn]; split <;> simp
  · norm_num

def test (k : ℕ) (f : Word n → ℝ) : ℝ := ∑ s, fourier f s * moment k s

lemma test_add (k : ℕ) (f g : Word n → ℝ) :
    test k (fun z => f z + g z) = test k f + test k g := by
  simp only [test, fourier, add_mul, expect_add_distrib, sum_add_distrib]

lemma test_sub (k : ℕ) (f g : Word n → ℝ) :
    test k (fun z => f z - g z) = test k f - test k g := by
  simp only [test, fourier, sub_mul, expect_sub_distrib, sum_sub_distrib]

lemma test_sum (k : ℕ) {I : Type} [Fintype I] (f : I → Word n → ℝ) :
    test k (fun z => ∑ i, f i z) = ∑ i, test k (f i) := by
  simp only [test, fourier, sum_mul, expect_sum_comm]
  rw [sum_comm]

lemma test_bound (k : ℕ) (f : Word n → ℝ) : |test k f| ≤ ∑ s, |fourier f s| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (moment_bound k s)

lemma test_local (s : Mask n) (g : Fin n → Urn k) (hg : InjOn s g)
    (f : Word n → ℝ) (hf : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) :
    test k f = 𝔼 σ, f (draw g σ) := by
  calc
    _ = ∑ t, fourier f t * (𝔼 σ, chi t (draw g σ)) := by
      refine sum_congr rfl (fun t _ => ?_)
      by_cases ht : t ⊆ s
      · rw [moment_eq t g (fun i hi j hj => hg i (ht hi) j (ht hj))]
      obtain ⟨i, hi, his⟩ := not_subset.mp ht
      let a : Word n := fun j => if j = i then true else false
      have h : (fun z => f (Swap.shift z a)) = f := by
        funext z
        refine hf _ _ (fun j hj => ?_)
        have hji : j ≠ i := by rintro rfl; contradiction
        simp [Swap.shift, a, hji]
      have ha : chi t a = -1 := by
        unfold chi
        rw [prod_eq_single_of_mem i hi]
        · simp [a,sgn]
        · intro j _ hj; simp [a,hj,sgn]
      have u := Swap.fourier_shift f t a
      rw [h,ha] at u
      rw [show fourier f t = 0 by linarith,zero_mul,zero_mul]
    _ = _ := by simp only [mul_expect, ← expect_sum_comm, Swap.inversion]

lemma test_const (hk : 0 < k) (a : ℝ) : test k (n:=n) (fun _ => a) = a := by
  obtain ⟨g,hg⟩ := exists_tags hk (∅ : Mask n) (by simp)
  rw [test_local ∅ g hg _ (fun _ _ _ => rfl), Fintype.expect_const]

lemma test_positive (hk : 0 < k) {f : Word n → ℝ} (hf : Conical (2*k) f) :
    0 ≤ test k f := by
  induction hf with
  | localTerm s hs f hn hc =>
    obtain ⟨g,hg⟩ := exists_tags hk s hs
    rw [test_local s g hg _ hc]
    exact expect_nonneg (fun _ _ => hn _)
  | add _ _ hi hj =>
    rw [test_add]
    exact add_nonneg hi hj

lemma sgn_square (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

lemma test_pair (hk : 0 < k) (i j : Fin n) (hij : i ≠ j) :
    (2*(k:ℝ)-1) * test k (fun z => sgn (z i) * sgn (z j)) = -1 := by
  let x : Urn k := (⟨0,hk⟩,false)
  let T := test k (fun z : Word n => sgn (z i) * sgn (z j))
  have hp (y : Urn k) : (𝔼 σ : Equiv.Perm (Urn k), sgn (σ x).2 * sgn (σ y).2) =
      if y = x then 1 else T := by
    by_cases h : y = x
    · subst y; simp [sgn_square]
    let g (t : Fin n) := if t = i then x else y
    have hg : InjOn {i,j} g := by
      intro a ha b hb
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
        simp [g, hij.symm, h, Ne.symm h]
    rw [ite_eq_right h]
    unfold T
    rw [test_local {i,j} g hg _ (by
      intro a b he
      rw [he i (by simp),he j (by simp)])]
    simp [draw,g,hij.symm]
  have h0 (σ : Equiv.Perm (Urn k)) : (∑ y, sgn (σ x).2 * sgn (σ y).2) = 0 := by
    rw [← mul_sum, Equiv.sum_comp σ (fun z : Urn k => sgn z.2)]
    simp [Urn,Fintype.sum_prod_type,sgn]
  have he : (∑ y : Urn k, if y = x then (1:ℝ) else T) = 0 := by
    simp_rw [← hp]
    rw [← expect_sum_comm]
    simp [h0]
  have h1 (y : Urn k) : (if y = x then (1:ℝ) else T) =
      (if y = x then 1-T else 0) + T := by split <;> ring
  simp only [h1, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul, Urn, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat] at he
  change (2*(k:ℝ)-1) * T = -1
  linarith

lemma test_quadratic (hk : 0 < k) :
    (2*(k:ℝ)-1) * test k (fun z : Word n => (∑ i, sgn (z i))^2) =
      (n:ℝ)*(2*k-n) := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [test_sum k (fun i z => ∑ j, sgn (z i) * sgn (z j))]
  have hs (i : Fin n) := test_sum k (fun j : Fin n => fun z : Word n => sgn (z i) * sgn (z j))
  simp_rw [hs]
  have h (i j : Fin n) :
      (2*(k:ℝ)-1) * test k (fun z => sgn (z i) * sgn (z j)) =
        (if j = i then 2*(k:ℝ) else 0) - 1 := by
    by_cases hji : j = i
    · subst j
      simp [sgn_square,test_const hk]
    · rw [test_pair hk i j (Ne.symm hji), ite_eq_right hji]; ring
  simp only [mul_sum,h, sum_sub_distrib,sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  ring
end CliqueLP
