module
public import Lifting.Collision.Sample
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

public section
namespace Collision
open Finset
open scoped Classical BigOperators
noncomputable section

namespace Menus
variable {I D : Type} {j k : ℕ}

/-- A public predicate on tuples accepts the feasible tags on distinct slots. -/
private def accepts (idx : D → I) (H : (Fin j → D) → Prop) (f : D → Prop) : Prop :=
  ∀ q, Function.Injective (idx ∘ q) → (∀ r, f (q r)) → H q

/-- Density measured only on the actual tags in the current private row. -/
private def density (U : Finset I) (v : I → D) (H : (Fin j → D) → Prop) : ℝ :=
  𝔼 u : Fin j → ↥U, if H (fun i => v (u i).val) then 1 else 0

private def chance (U : Finset I) (v : I → D) (P : D → Prop) : ℝ :=
  𝔼 i : ↥U, if P (v i.val) then 1 else 0

private theorem chance_eq (U : Finset I) (v : I → D) (P : D → Prop) :
    chance U v P = ((U.filter (fun i => P (v i))).card : ℝ) / U.card := by
  rw [chance, Fintype.expect_eq_sum_div_card, Fintype.card_coe]
  congr 1
  exact (sum_attach U (fun i => if P (v i) then (1:ℝ) else 0)).trans
    (sum_boole (fun i => P (v i)) U)

private theorem density_one (U : Finset I) (v : I → D) (H : (Fin 1 → D) → Prop) :
    density U v H = chance U v (fun d => H (fun _ => d)) := by
  unfold density chance
  symm
  exact Fintype.expect_equiv (Equiv.funUnique (Fin 1) (↥U)).symm _ _ (fun i => rfl)

private def degree (H : (Fin (j+1) → D) → Prop) (q : Fin j → D) (d : D) : Prop :=
  H (Fin.cons d q)

private theorem density_succ (U : Finset I) (v : I → D) (H : (Fin (j+1) → D) → Prop) :
    density U v H = 𝔼 u : Fin j → ↥U, chance U v (degree H (fun r => v (u r).val)) := by
  unfold density chance degree
  rw [← expect_product', univ_product_univ]
  symm
  apply Fintype.expect_equiv
    ((Equiv.prodComm _ _).trans (Fin.consEquiv fun _ : Fin (j+1) => ↥U))
  intro p
  change (if H (Fin.cons (v p.2.val) (fun r => v (p.1 r).val)) then (1:ℝ) else 0) =
    (if H (fun i => v ((Fin.cons (α := fun _ : Fin (j+1) => ↥U) p.2 p.1 i : ↥U).val)) then (1:ℝ) else 0)
  have : Fin.cons (v p.2.val) (fun r => v (p.1 r).val) =
      (fun i : Fin (j+1) => v ((Fin.cons (α := fun _ : Fin (j+1) => ↥U) p.2 p.1 i : ↥U).val)) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [this]

private def retain (idx : D → I) (H : (Fin (j+1) → D) → Prop) (q : Fin j → D)
    (d : D) : Prop := (∃ r, idx d = idx (q r)) ∨ degree H q d

private theorem retain_covers {idx : D → I} {H : (Fin (j+1) → D) → Prop}
    {f : D → Prop} (ha : accepts idx H f) {q : Fin j → D}
    (hi : Function.Injective (idx ∘ q)) (hq : ∀ r, f (q r)) (d : D) (hd : f d) :
    retain idx H q d := by
  by_cases h : ∃ r, idx d = idx (q r)
  · exact Or.inl h
  right
  apply ha
  · intro u w huw
    cases u using Fin.cases <;> cases w using Fin.cases <;>
      simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ] at huw ⊢
    · exact (h ⟨_, huw⟩).elim
    · exact (h ⟨_, huw.symm⟩).elim
    · exact congrArg Fin.succ (hi huw)
  · intro i
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact hd
    · exact hq _

private theorem retain_card [DecidableEq I] {idx : D → I} {U : Finset I} {v : I → D}
    (hi : ∀ i ∈ U, idx (v i) = i) (H : (Fin (j+1) → D) → Prop) (q : Fin j → D) :
    (U.filter fun i => retain idx H q (v i)).card ≤
      j + (U.filter fun i => degree H q (v i)).card := by
  let s : Finset I := univ.image (idx ∘ q)
  have hs : s.card ≤ j := card_image_le.trans (by simp)
  refine (card_le_card (t := s ∪ (U.filter fun i => degree H q (v i))) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right hs _))
  intro i hi'
  obtain ⟨hu, h⟩ := mem_filter.mp hi'
  apply mem_union.mpr
  rcases h with ⟨r, hr⟩ | h
  · left
    exact mem_image.mpr ⟨r, mem_univ _, hr.symm.trans (hi i hu)⟩
  · exact Or.inr (mem_filter.mpr ⟨hu,h⟩)

private def small (k : ℕ) (U : Finset I) (v : I → D) (P : D → Prop) : Prop :=
  2*k*(U.filter fun i => P (v i)).card ≤ (2*k-1)*U.card

private theorem small_of_low {U : Finset I} {v : I → D} {P Q : D → Prop}
    (hk : 2 ≤ k) (hm : k ≤ U.card)
    (hc : (U.filter fun i => P (v i)).card ≤ k-1 + (U.filter fun i => Q (v i)).card)
    (hq : chance U v Q ≤ 3*(8*(k:ℝ))⁻¹) : small k U v P := by
  rw [chance_eq] at hq
  have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm' : 0 < (U.card : ℝ) := by exact_mod_cast (show 0 < U.card by omega)
  have h : 8*k*(U.filter fun i => Q (v i)).card ≤ 3*U.card := by
    rw [← div_eq_mul_inv] at hq
    have hq' := (div_le_div_iff₀ hm' (by positivity)).mp hq
    rw [mul_comm] at hq'
    exact_mod_cast hq'
  unfold small
  have ha := Nat.mul_le_mul_left (8*k) hc
  have hb := Nat.mul_le_mul_right (k-1) hm
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_one] at ha
  rw [Nat.mul_sub, Nat.mul_one, Nat.mul_sub, Nat.mul_one] at hb
  rw [Nat.sub_mul, Nat.one_mul]
  have he : 8*k*(U.filter fun i => P (v i)).card =
      4*(2*k*(U.filter fun i => P (v i)).card) := by ring
  have hf : 8*k*k = 8*(k*k) := by ring
  have hg : U.card*k = k*U.card := Nat.mul_comm _ _
  rw [he, hf] at ha
  rw [hg] at hb
  rw [Nat.mul_assoc 2 k U.card]
  have hkk := Nat.le_mul_of_pos_right k (show 0 < k by omega)
  have hku := Nat.le_mul_of_pos_left U.card (show 0 < k by omega)
  omega

private theorem density_reduce {U : Finset I} {v : I → D} {H : (Fin (j+1) → D) → Prop}
    {H' : (Fin j → D) → Prop} (hk : 2 ≤ k)
    (hd : density U v H ≤ ((8*k:ℝ)⁻¹)^(j+1))
    (h : ∀ q, H' q → (8*(k:ℝ))⁻¹ ≤ chance U v (degree H q)) :
    density U v H' ≤ ((8*k:ℝ)⁻¹)^j := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply le_of_mul_le_mul_right _ (show 0 < (8*(k:ℝ))⁻¹ by positivity)
  rw [← pow_succ]
  refine le_trans ?_ hd
  rw [density_succ, density, expect_mul]
  apply expect_le_expect
  intro u _
  split
  · rw [one_mul]
    exact h _ ‹_›
  · rw [zero_mul]
    exact expect_nonneg (fun _ _ => by split <;> norm_num)

private def good (idx : D → I) (H : (Fin j → D) → Prop) (k : ℕ)
    (U : Finset I) (v : I → D) (menu : Finset (D → Prop)) : Prop :=
  (∀ P ∈ menu, small k U v P) ∧
  ∀ f, accepts idx H f → ∃ P ∈ menu, ∀ d, f d → P d

private theorem good_one {idx : D → I} {H : (Fin 1 → D) → Prop}
    {U : Finset I} {v : I → D} (hk : 2 ≤ k) (hm : k ≤ U.card)
    (hd : density U v H ≤ ((8*k:ℝ)⁻¹)^1) :
    good idx H k U v {fun d => H (fun _ => d)} := by
  rw [density_one, pow_one] at hd
  constructor
  · intro P hP
    obtain rfl := mem_singleton.mp hP
    refine small_of_low (Q := fun d => H (fun _ => d)) hk hm
      (Nat.le_add_left _ _) (hd.trans ?_)
    have : 0 ≤ (8*(k:ℝ))⁻¹ := by positivity
    linarith
  · intro f hf
    exact ⟨_, mem_singleton_self _, fun d h => hf _ (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => h)⟩

/-- Extend a menu for high degree prefixes by every low degree prefix.
The prefix determines which exceptional slots must be retained. -/
private def extend [Fintype D] (idx : D → I) (H : (Fin (j+1) → D) → Prop)
    (H' : (Fin j → D) → Prop) (menu : Finset (D → Prop)) : Finset (D → Prop) :=
  menu ∪ (univ.filter fun q => ¬H' q).image (retain idx H)

private theorem good_succ [Fintype D] [DecidableEq I] {idx : D → I}
    {H : (Fin (j+1) → D) → Prop} {H' : (Fin j → D) → Prop}
    {U : Finset I} {v : I → D} {menu : Finset (D → Prop)}
    (hk : 2 ≤ k) (hm : k ≤ U.card) (hj : j+1 ≤ k)
    (hi : ∀ i ∈ U, idx (v i) = i)
    (hlow : ∀ q, ¬H' q → chance U v (degree H q) ≤ 3*(8*(k:ℝ))⁻¹)
    (hg : good idx H' k U v menu) :
    good idx H k U v (extend idx H H' menu) := by
  constructor
  · intro P hP
    rcases mem_union.mp hP with h | h
    · exact hg.1 P h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact small_of_low hk hm ((retain_card hi H q).trans
      (Nat.add_le_add_right (by omega) _)) (hlow q (mem_filter.mp hq).2)
  · intro f hf
    by_cases h : accepts idx H' f
    · obtain ⟨P,hP,hfP⟩ := hg.2 f h
      exact ⟨P,mem_union.mpr (Or.inl hP),hfP⟩
    unfold accepts at h
    push Not at h
    obtain ⟨q,hqi,hqf,hq⟩ := h
    refine ⟨retain idx H q,mem_union.mpr (Or.inr ?_),retain_covers hf hqi hqf⟩
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,hq⟩,rfl⟩

private def empirical {s : ℕ} (H : (Fin (j+1) → D) → Prop)
    (w : Fin s → D) (q : Fin j → D) : ℝ :=
  𝔼 t, if degree H q (w t) then 1 else 0

private theorem approximate {a : ℕ} [Fintype D] {U : Finset I}
    (hk : 2 ≤ k) (hm : k ≤ U.card) (v : I → D) (H : (Fin (j+1) → D) → Prop)
    (ha : Fintype.card (Fin j → D) ≤ 2^(a*k)) :
    ∃ w : Fin (sampleFactor k * (a*k+1)) → D,
      (∀ q, 2*(8*(k:ℝ))⁻¹ < empirical H w q → (8*(k:ℝ))⁻¹ ≤ chance U v (degree H q)) ∧
      (∀ q, ¬ 2*(8*(k:ℝ))⁻¹ < empirical H w q → chance U v (degree H q) ≤ 3*(8*(k:ℝ))⁻¹) := by
  have hU : U.Nonempty := card_pos.mp (by omega)
  let : Nonempty (↥U) := hU.to_subtype
  obtain ⟨w,hw⟩ := sample hk ha (fun q (i : ↥U) =>
      if degree H q (v i.val) then (1:ℝ) else 0) (by intros; split <;> norm_num)
  refine ⟨fun t => v (w t).val, ?_, ?_⟩
  · intro q hq
    have hw' := abs_le.mp (hw q)
    rw [one_div] at hw'
    unfold chance
    unfold empirical at hq
    linarith
  · intro q hq
    have hw' := abs_le.mp (hw q)
    rw [one_div] at hw'
    unfold chance
    unfold empirical at hq
    linarith

/-- A single menu encodes all messages Alice would send on the path of
successively lower arities. Bob needs only its index and returns the index of
one predicate in it. The entire menu is fixed before his input is used. -/
private theorem menus [Fintype D] [DecidableEq I] {a : ℕ}
    (hk : 2 ≤ k) (ha : Fintype.card D ≤ 2^a) (idx : D → I)
    (n : ℕ) (hn : n+1 ≤ k) (H : (Fin (n+1) → D) → Prop) :
    ∃ list : Finset (Finset (D → Prop)),
      list.card ≤ 2^(a * (sampleFactor k * (a*k+1)) * (n+1)) ∧
      (∀ menu ∈ list, menu.card ≤ (n+1) * 2^(a*k)) ∧
      ∀ (U : Finset I) (v : I → D), k ≤ U.card → (∀ i ∈ U, idx (v i) = i) →
        density U v H ≤ ((8*k : ℝ)⁻¹)^(n+1) → ∃ menu ∈ list, good idx H k U v menu := by
  induction n with
  | zero =>
    refine ⟨{{fun d => H (fun _ => d)}}, ?_, ?_, ?_⟩
    · rw [card_singleton]
      exact Nat.one_le_two_pow
    · intro menu hm
      obtain rfl := mem_singleton.mp hm
      rw [card_singleton, zero_add, one_mul]
      exact Nat.one_le_two_pow
    · intro U v hm _ hd
      exact ⟨_, mem_singleton_self _, good_one hk hm hd⟩
  | succ n ih =>
    let s := sampleFactor k * (a*k+1)
    let H' (w : Fin s → D) (q : Fin (n+1) → D) := 2*(8*(k:ℝ))⁻¹ < empirical H w q
    have hn' : n+1 ≤ k := by omega
    have hc : Fintype.card (Fin (n+1) → D) ≤ 2^(a*k) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact (Nat.pow_le_pow_left ha _).trans
        ((Nat.pow_le_pow_right (by positivity : 0 < 2^a) hn').trans (pow_mul _ _ _).ge)
    choose lists hsize hlen hgood using fun w => ih hn' (H' w)
    let maps (w : Fin s → D) := (lists w).image (extend idx H (H' w))
    refine ⟨univ.biUnion maps, ?_, ?_, ?_⟩
    · refine (card_biUnion_le_card_mul univ maps _ (fun w _ =>
        card_image_le.trans (hsize w))).trans ?_
      rw [card_univ, Fintype.card_fun, Fintype.card_fin]
      refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha s)).trans ?_
      rw [← pow_mul, ← pow_add]
      unfold s
      apply Nat.pow_le_pow_right (by decide)
      exact le_of_eq (by ring)
    · intro menu hm
      obtain ⟨w,_,hw⟩ := mem_biUnion.mp hm
      obtain ⟨M,hM,rfl⟩ := mem_image.mp hw
      unfold extend
      rw [Nat.succ_mul]
      refine (card_union_le _ _).trans (Nat.add_le_add (hlen w M hM)
        (card_image_le.trans ((card_filter_le _ _).trans ?_)))
      rw [card_univ]
      exact hc
    · intro U v hm hi hd
      obtain ⟨w,hhigh,hlow⟩ := approximate hk hm v H hc
      have hred : density U v (H' w) ≤ ((8*k : ℝ)⁻¹)^(n+1) := density_reduce hk hd hhigh
      obtain ⟨M,hM,hg⟩ := hgood w U v hm hi hred
      exact ⟨extend idx H (H' w) M, mem_biUnion.mpr
        ⟨w,mem_univ _,mem_image.mpr ⟨M,hM,rfl⟩⟩,good_succ hk hm hn hi hlow hg⟩

end Menus

/-- Coefficient of the quadratic communication budget for a single shrink. -/
@[expose] def shrinkCost (k : ℕ) : ℕ := k * (sampleFactor k * (k+1) + k+1)

namespace Menus
variable {I D Y : Type} {k a : ℕ}

private theorem cost_bound (k a : ℕ) :
    2^(a * (sampleFactor k * (a*k+1)) * k) * (k*2^(a*k)) ≤
    2^(shrinkCost k * (a+1)^2) := by
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)).trans ?_
  rw [← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold shrinkCost
  calc
    _ ≤ (a+1) * (sampleFactor k * ((a+1)*(k+1))) * k + (k + a*k) := by
      gcongr <;> nlinarith
    _ = k * (sampleFactor k * (k+1)) * (a+1)^2 + k*(a+1) := by ring
    _ ≤ k * (sampleFactor k * (k+1)) * (a+1)^2 + k*((k+1)*(a+1)^2) := by
      gcongr
      exact (show a+1 ≤ (a+1)^2 by nlinarith).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    _ = _ := by ring

private def feasible (idx : D → I) (F : D → Y → Prop) (k : ℕ) (q : Fin k → D) : Prop :=
  Function.Injective (idx ∘ q) ∧ ∃ y, ∀ j, F (q j) y

private theorem feasible_density [DecidableEq I] {idx : D → I} {U : Finset I} {v : I → D}
    (hi : ∀ i ∈ U, idx (v i) = i) (F : D → Y → Prop) :
    density U v (feasible idx F k) =
      (𝔼 u : Fin k → ↥U,
        if Function.Injective (fun j => (u j).val) ∧ ∃ y, ∀ j, F (v (u j).val) y
        then (1:ℝ) else 0) := by
  unfold density feasible
  apply expect_congr rfl
  intro u _
  have h : idx ∘ (fun j => v (u j).val) = (fun j => (u j).val) :=
    funext fun j => hi _ (u j).property
  rw [h]
  congr 1

private def select (F : D → Y → Prop) (m : Finset (D → Prop)) (y : Y) : D → Prop :=
  if h : ∃ P ∈ m, ∀ d, F d y → P d then h.choose else fun _ => False

private theorem select_spec {idx : D → I} {F : D → Y → Prop} {U : Finset I}
    {v : I → D} {m : Finset (D → Prop)}
    (hg : good idx (feasible idx F k) k U v m) (y : Y) :
    select F m y ∈ m ∧ ∀ d, F d y → select F m y d := by
  have h : ∃ P ∈ m, ∀ d, F d y → P d :=
    hg.2 (fun d => F d y) (fun q hq hf => ⟨hq,y,hf⟩)
  rw [select, dite_eq_left h]
  exact h.choose_spec

private theorem boundedEncoding {α : Type} [Nonempty α] {s : Finset α} {n : ℕ}
    (h : s.card ≤ n) : ∃ (enc : ↥s ↪ Fin n) (dec : Fin n → α), ∀ p, dec (enc p) = p.val := by
  let e : ↥s ↪ Fin n := (Fintype.equivFin ↥s).toEmbedding.trans
    (Fin.castLEEmb (by rwa [Fintype.card_coe]))
  refine ⟨e, fun t => if he : ∃ p, e p = t then he.choose.val else Classical.arbitrary α, ?_⟩
  intro p
  have he : ∃ q, e q = e p := ⟨p,rfl⟩
  dsimp only
  rw [dite_eq_left he, e.injective he.choose_spec]

end Menus

open Menus in
/-- Compress one step of the private-set protocol into a bounded partition.
The row part of each leaf fixes a menu, the column part selects a predicate
from that menu. Each accepted predicate keeps a smaller private candidate set
that still contains every feasible actual index at this leaf. -/
theorem shrink {X Y I D : Type} [Fintype D] [DecidableEq I]
    {k a : ℕ} (hk : 2 ≤ k) (ha : Fintype.card D ≤ 2^a)
    (S : X → Prop) (U : X → Finset I) (tag : X → I → D) (idx : D → I) (F : D → Y → Prop)
    (hm : ∀ x, S x → k ≤ (U x).card)
    (hi : ∀ x, S x → ∀ i ∈ U x, idx (tag x i) = i)
    (hd : ∀ x, S x → (𝔼 u : Fin k → ↥(U x),
      if Function.Injective (fun j => (u j).val) ∧ ∃ y, ∀ j, F (tag x (u j).val) y
      then (1 : ℝ) else 0) ≤ ((8*k : ℝ)⁻¹)^k) :
    ∃ (A : Fin (2^(shrinkCost k * (a+1)^2)) → X → Prop)
      (B : Fin (2^(shrinkCost k * (a+1)^2)) → Y → Prop)
      (V : Fin (2^(shrinkCost k * (a+1)^2)) → X → Finset I),
      (∀ x y, S x → ∃! t, A t x ∧ B t y) ∧
      (∀ t x, A t x → S x ∧ V t x ⊆ U x ∧ 2*k*(V t x).card ≤ (2*k-1)*(U x).card) ∧
      (∀ t x y, A t x → B t y → ∀ i ∈ U x, F (tag x i) y → i ∈ V t x) := by
  let H := feasible idx F k
  have base :
      ∃ list : Finset (Finset (D → Prop)),
        list.card ≤ 2^(a * (sampleFactor k * (a*k+1)) * k) ∧
        (∀ menu ∈ list, menu.card ≤ k * 2^(a*k)) ∧
        ∀ x, S x → ∃ menu ∈ list, good idx H k (U x) (tag x) menu := by
    have aux : ∀ j : ℕ, 0 < j → j ≤ k → ∀ H' : (Fin j → D) → Prop,
        ∃ list : Finset (Finset (D → Prop)),
          list.card ≤ 2^(a * (sampleFactor k * (a*k+1)) * j) ∧
          (∀ menu ∈ list, menu.card ≤ j * 2^(a*k)) ∧
          ∀ (W : Finset I) (v : I → D), k ≤ W.card → (∀ i ∈ W, idx (v i) = i) →
            density W v H' ≤ ((8*k : ℝ)⁻¹)^j → ∃ menu ∈ list, good idx H' k W v menu := by
      rintro (_ | j) hj hj' H'
      · omega
      · exact menus hk ha idx j hj' H'
    obtain ⟨list,hℓ,hm',hg⟩ := aux k (by omega) le_rfl H
    refine ⟨list,hℓ,hm',fun x hx => hg (U x) (tag x) (hm x hx) (hi x hx) ?_⟩
    rw [show H = feasible idx F k from rfl, feasible_density (hi x hx)]
    exact hd x hx
  obtain ⟨list,hℓ,hm',hg⟩ := base
  let pairs := list.biUnion fun m => m.image fun P => (m,P)
  have hp : pairs.card ≤ 2^(shrinkCost k * (a+1)^2) := by
    refine (card_biUnion_le_card_mul list _ _ (fun m h =>
      card_image_le.trans (hm' m h))).trans ?_
    exact (Nat.mul_le_mul_right _ hℓ).trans (cost_bound k a)
  obtain ⟨enc,dec,hdec⟩ := boundedEncoding hp
  let M (x : X) := if hx : S x then (hg x hx).choose else ∅
  have hM (x) (hx : S x) : M x ∈ list ∧ good idx H k (U x) (tag x) (M x) := by
    rw [show M x = _ from dite_eq_left hx]
    exact (hg x hx).choose_spec
  have pair_mem (p : ↥pairs) : p.val.2 ∈ p.val.1 := by
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp p.property
    obtain ⟨P,hP,h⟩ := mem_image.mp hm
    rw [← h]
    exact hP
  refine ⟨(fun t x => S x ∧ ∃ p : ↥pairs, enc p = t ∧ M x = p.val.1),
    (fun t y => select F (dec t).1 y = (dec t).2),
    (fun t x => (U x).filter fun i => (dec t).2 (tag x i)), ?_, ?_, ?_⟩
  · intro x y hx
    obtain ⟨hmx,hg'⟩ := hM x hx
    have hpair : (M x, select F (M x) y) ∈ pairs := by
      exact mem_biUnion.mpr ⟨M x,hmx,mem_image.mpr ⟨_,(select_spec hg' y).1,rfl⟩⟩
    let p : ↥pairs := ⟨_,hpair⟩
    refine ⟨enc p, ⟨⟨hx,p,rfl,rfl⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [hdec]
    · rintro _ ⟨⟨_,q,rfl,hq⟩,hsel⟩
      rw [hdec] at hsel
      apply congrArg enc
      apply Subtype.ext
      exact Prod.ext hq.symm (by rw [← hsel, ← hq])
  · rintro _ x ⟨hx,p,rfl,hmx⟩
    dsimp only
    rw [hdec]
    refine ⟨hx,filter_subset _ _, (hM x hx).2.1 _ ?_⟩
    rw [hmx]
    exact pair_mem p
  · rintro _ x y ⟨hx,p,rfl,hmx⟩ hsel i hi' hf
    dsimp only
    rw [hdec] at hsel ⊢
    rw [← hsel, ← hmx]
    exact mem_filter.mpr ⟨hi',(select_spec (hM x hx).2 y).2 _ hf⟩

end
end Collision
