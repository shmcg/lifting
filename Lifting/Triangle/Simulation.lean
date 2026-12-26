module

public import Lifting.Triangle.Compile
public import Lifting.Triangle.Round
public import Lifting.Triangle.Family
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! # From simultaneous representatives to a rectangle DAG -/

namespace TriangleLift
open Finset
open scoped Classical

/-- Binary covers with children earlier in the order. A full root may
always be labelled by constant zero scores. -/
structure TriangleDAG {X Y Z : Type*} (R : X → Y → Z → Prop) (s : ℕ) where
  a : Fin s → X → ℝ
  b : Fin s → Y → ℝ
  root : Fin s
  row : ∀ x, a root x = 0
  col : ∀ y, b root y = 0
  step : ∀ v, (∃ z, ∀ x y, b v y ≤ a v x → R x y z) ∨
    ∃ u w, u < v ∧ w < v ∧ ∀ x y, b v y ≤ a v x →
      b u y ≤ a u x ∨ b w y ≤ a w x

variable {X Y Z T J : Type} {U W : J → Type} {s c : ℕ} {R : X → Y → Z → Prop} {Q : ∀ i, U i → W i → T → Prop}

/-- Only the row chooses the seed. For the selected seed, dense pieces
of a public row set and a private column set transfer any valid answer. -/
def Representatives (R : X → Y → Z → Prop) (Q : ∀ i, U i → W i → Z → Prop) (ok : J → Prop)
    (c : ℕ) [Fintype X] [DecidableEq X] : Prop :=
  let j := 210*c
  let u := (127/128 : ℝ)^j * (1/128 : ℝ)^c
  ∀ L H : Finset (Finset X),
    (L.card : ℝ) ≤ (257/128 : ℝ)^j*256^c →
    (∀ T ∈ L, T.card * 2^j = Fintype.card X) →
    (H.card : ℝ) ≤ (257/128 : ℝ)^j*256^c →
    ∃ (i : J) (N : ℕ) (seed : U i → Fin N) (S : U i → Finset X) (V : Fin N → W i → Finset Y),
      ok i ∧
      N ≤ 2^(2833*c) ∧ (∀ x, (S x).Nonempty) ∧ (∀ i y, (V i y).Nonempty) ∧
      (∀ x, ∀ T ∈ L, ((S x ∩ T).card : ℝ) < u * (S x).card) ∧
      ∀ x y, ∀ T ∈ H, u * (S x).card ≤ ((S x ∩ T).card : ℝ) →
        ∀ D ⊆ V (seed x) y, (V (seed x) y).card ≤ D.card * 2^c →
        ∀ z, (∀ p ∈ T, ∀ q ∈ D, R p q z) → Q i x y z

private theorem count (hc : 1 ≤ c) (hs : s ≤ 2^c) {N : ℕ}
    (hN : N ≤ 2^(2833*c)) :
    let K := N * 2^(210*c)
    s * (K * (2*K+1)) + (2*K+1) ≤ 2^(6090*c) := by
  intro K
  have h : K ≤ 2^(3043*c) := by
    rw [show 3043*c = 2833*c+210*c by omega, pow_add]
    exact Nat.mul_le_mul_right _ hN
  have h1 : 1 ≤ 2^(3043*c) := Nat.one_le_pow _ _ (by decide)
  have h2 : 2*K+1 ≤ 2^(2+3043*c) := by rw [pow_add]; omega
  calc
    _ ≤ 2^c * (2^(3043*c) * 2^(2+3043*c)) + 2^(2+3043*c) :=
      Nat.add_le_add (Nat.mul_le_mul hs (Nat.mul_le_mul h h2)) h2
    _ ≤ 2^(c+(3043*c+(2+3043*c))) + 2^(c+(3043*c+(2+3043*c))) := by
      rw [← pow_add, ← pow_add]
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _
    _ ≤ _ := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The output may identify the old vertex and a fixed threshold inside
its triangle. The representative lemma chooses the relevant coordinates
once for the whole DAG. -/
theorem simulate {ok : J → Prop} {R' : X → Y → T → Prop}
    [Nonempty T] [Fintype X] [DecidableEq X] [Fintype Y]
    (P : TriangleDAG R s) (hc : 1 ≤ c) (hs : s ≤ 2^c)
    (hdiv : 2^(210*c) ∣ Fintype.card X) (reps : Representatives R' Q ok c)
    (link : ∀ v z, (∀ x y, P.b v y ≤ P.a v x → R x y z) →
      ∀ t : ℝ, ∃ a, ∀ p q, t ≤ P.a v p → P.b v q ≤ t → R' p q a) :
    ∃ i, ok i ∧ RectDAG (Q i) (2^(6090*c)) := by
  let j := 210*c
  let u := (127/128 : ℝ)^j * (1/128 : ℝ)^c
  let b := (1:ℝ) / 2^c
  have hu : 0 < u := by unfold u; positivity
  have hb : 0 < b := by unfold b; positivity
  have hu' : u+u ≤ b := by
    have h₁ : (127/128:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h₂ : (1/128:ℝ)^c ≤ (1/4:ℝ)^c := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h₃ : (2:ℝ) ≤ 2^c := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc
    have h₄ : (1/4:ℝ)^c * 2^c ≤ (1/2:ℝ)^c := by rw [← mul_pow]; norm_num
    have h₅ : u ≤ (1/4:ℝ)^c :=
      (mul_le_of_le_one_left (by positivity) h₁).trans h₂
    unfold b
    rw [← one_div_pow]
    linarith [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (1/4:ℝ)^c)]
  have sb : (s:ℝ) * b ≤ 1 := by
    unfold b
    rw [← div_eq_mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hs
  obtain ⟨L,H,K,level,hL,ht,hH,hK,hmem,hlev,hatt,htail,hcost⟩ :=
    families P.a hc hs hdiv
  obtain ⟨d,N,seed,S,V,hd,hN,hS,hV,hlight,hit⟩ := reps L H hL ht hH
  refine ⟨d,hd,?_⟩
  have hr (x) : level P.root x = 0 := by
    obtain ⟨y,hy⟩ := hatt P.root x
    exact hy.symm.trans (P.row y)
  obtain ⟨A,B,hA,ha,hb',cover,row,col⟩ :=
    round_uniform P.a P.b P.root P.col K level hmem hlev hr S
      (fun w : Fin N × W d => V w.1 w.2) hS (fun w => hV w.1 w.2)
      (fun _ _ => u) (fun _ _ => u) (fun _ _ => b)
      (fun _ _ => hu) (fun _ _ => hb) (fun _ _ => hu.le)
      (fun i z x => hcost (S z) (hlight z) i x)
      (fun _ => by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_left hu' (by positivity)).trans sb)
      (fun _ => by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sb)
  have result : RectDAG (Q d) (s * ((N*2^j) * (2*(N*2^j)+1)) + (2*(N*2^j)+1)) := by
    have hh := compile (R := Q d) seed A (fun v i y => B v (i,y)) K (2^j) hK hA P.root ha
      (fun i y => hb' (i,y))
    rw [Fintype.card_fin] at hh
    apply hh
    intro v
    rcases P.step v with ⟨z,hz⟩|⟨i,k,hi,hk,hc'⟩
    · left
      intro t _
      obtain ⟨a,ha'⟩ := link v z hz t
      refine ⟨a,?_⟩
      intro x y hx hy
      let w := (seed x,y)
      let D := (V (seed x) y).filter fun q => P.b v q ≤ B v w
      have hd : (V (seed x) y).card ≤ D.card * 2^c := by
        have h : (1:ℝ) / 2^c * (V (seed x) y).card ≤ (D.card:ℝ) := col v w
        rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at h
        exact_mod_cast h
      refine hit x y _ (htail v (A v x) (hA v x)) ?_ D (filter_subset _ _) hd a ?_
      · simp only [inter_filter,inter_univ]
        exact row v x
      · intro p hp q hq
        exact ha' p q (hx.trans (mem_filter.mp hp).2) ((mem_filter.mp hq).2.trans hy)
    · exact .inr ⟨i,k,hi,hk,fun x y => cover v i k hi hk hc' x (seed x,y)⟩
  obtain ⟨l,hl,hs',htop⟩ := result
  exact ⟨l,hl,hs'.trans (count hc hs hN),htop⟩

end TriangleLift
