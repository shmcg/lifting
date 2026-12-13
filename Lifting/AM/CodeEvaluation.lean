/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.CodeSerialization
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# From one-point evaluations to systematic square codes

The external geometric input consists of rational point evaluations, a lower
bound from Riemann–Roch and the zero bound for functions with one allowed
pole. At scale `d` we take pole orders `2*d` and `4*d` at the distinguished
point and evaluate at `6*d` other points. Row reduction supplies systematic
coordinates for every requested dimension up to `d`.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

/-- An algebra of functions regular away from a distinguished point. The
filtration models the spaces L(mP) and the evaluation map uses 6d distinct
rational points away from P. -/
structure TowerEvaluation (K R : Type) [Field K] [CommRing R] [Algebra K R] (d : ℕ) where
  g : ℕ
  genus : g ≤ d
  ev : R →ₐ[K] (Fin (6*d) → K)
  pole : ℕ → Submodule K R
  mono : Monotone pole
  mul_mem : ∀ {a b} {x y}, x ∈ pole a → y ∈ pole b → x*y ∈ pole (a+b)
  rr : ∀ m, m + 1 ≤ Module.finrank K (pole m) + g
  zeros : ∀ {m} {x}, x ∈ pole m → x ≠ 0 → (univ.filter fun i => ev x i = 0).card ≤ m

/-- Numerical tower input over the field of order 64. At level i, genus
at most 8^i and at least 6·8^i + 1 rational points suffice. -/
def HasTowerEvaluations : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Fintype K), Fintype.card K = 64 ∧
    ∀ i : ℕ, 1 ≤ i → ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R),
      Nonempty (TowerEvaluation K R (8^i))

/-- Choose a nonzero coordinate, pass to its kernel, then correct the
remaining coordinates for the first pivot. -/
private theorem informationSet (K : Type) [Field K] (ι : Type) (r : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V]
      (f : V →ₗ[K] (ι → K)), Function.Injective f → r ≤ Module.finrank K V →
      ∃ (pos : Fin r → ι) (pick : (Fin r → K) → V),
        ∀ u i, f (pick u) (pos i) = u i := by
  induction r with
  | zero =>
    intro V _ _ _ f _ _
    exact ⟨Fin.elim0, fun _ => 0, fun _ i => Fin.elim0 i⟩
  | succ r ih =>
    intro V _ _ _ f hf hr
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank K V by omega)
    obtain ⟨i, hi⟩ : ∃ i, f x i ≠ 0 := by
      by_contra! h
      exact hx (hf (by rw [map_zero]; exact funext h))
    let v := (f x i)⁻¹ • x
    have hv : f v i = 1 := by simp [v, hi]
    let l : V →ₗ[K] K := (LinearMap.proj i).comp f
    have hd : r ≤ Module.finrank K l.ker := by
      have h₁ := l.finrank_range_add_finrank_ker
      have h₂ := l.range.finrank_le
      rw [Module.finrank_self] at h₂
      omega
    obtain ⟨pos, pick, hp⟩ :=
      ih l.ker (f.comp l.ker.subtype) (hf.comp l.ker.subtype_injective) hd
    let rest := fun (u : Fin (r+1) → K) (j : Fin r) => u j.succ - u 0 * f v (pos j)
    refine ⟨Fin.cons i pos, fun u => u 0 • v + (pick (rest u)).val, ?_⟩
    intro u j
    refine Fin.cases ?_ (fun k => ?_) j
    · have hz : f (pick (rest u)).val i = 0 := LinearMap.mem_ker.mp (pick (rest u)).property
      simp [hv, hz]
    · have he : f (pick (rest u)).val (pos k) = rest u k := hp _ _
      simp [he, rest]

namespace TowerEvaluation

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {d r : ℕ}
  (T : TowerEvaluation K R d)

private theorem injective (hd : 0 < d) :
    Function.Injective (T.ev.toLinearMap.comp (T.pole (2*d)).subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change T.ev x.val = 0 at hx
  apply Subtype.ext
  change x.val = 0
  by_contra h
  have hz := T.zeros x.property h
  simp [hx] at hz
  omega

private theorem distance {x y : R} (hx : x ∈ T.pole (4*d)) (hy : y ∈ T.pole (4*d))
    (hne : T.ev x ≠ T.ev y) :
    6*d ≤ 3 * (univ.filter fun i => T.ev x i ≠ T.ev y i).card := by
  have hn : x - y ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg T.ev h))
  have hz := T.zeros ((T.pole (4*d)).sub_mem hx hy) hn
  simp only [map_sub, Pi.sub_apply, sub_eq_zero] at hz
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => T.ev x i = T.ev y i)
  rw [card_univ, Fintype.card_fin] at hc
  simp only [ne_eq]
  omega

/-- The products of evaluations from L(2dP) lie in the evaluation code
from L(4dP), whose relative distance is at least one third. -/
theorem square (T : TowerEvaluation K R d) (hd : 0 < d) (hr : r ≤ d) :
    Nonempty (FieldSquareCode K r (6*d)) := by
  let f := T.ev.toLinearMap.comp (T.pole (2*d)).subtype
  let := FiniteDimensional.of_injective f (T.injective hd)
  have hdim : r ≤ Module.finrank K (T.pole (2*d)) := by
    have hg := T.genus
    have hm := T.rr (2*d)
    omega
  obtain ⟨pos, pick, hp⟩ := informationSet K _ r _ f (T.injective hd) hdim
  let S := (T.pole (4*d)).map T.ev.toLinearMap
  refine ⟨{
    encode := fun u => T.ev (pick u).val
    pos := pos
    systematic := hp
    carrier := S
    zero_mem := S.zero_mem
    add_mem := S.add_mem
    mul_mem := ?_
    distance := ?_ }⟩
  · intro u v
    exact Submodule.mem_map.mpr ⟨_, T.mono (show 2*d+2*d ≤ 4*d by omega)
      (T.mul_mem (pick u).property (pick v).property), map_mul T.ev _ _⟩
  · intro u v hu hv hne
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp (show u ∈ S from hu)
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp (show v ∈ S from hv)
    exact T.distance hx hy hne

end TowerEvaluation

private theorem tower_scale (r : ℕ) (hr : 0 < r) :
    ∃ i : ℕ, 1 ≤ i ∧ r ≤ 8^i ∧ 8^i ≤ 8*r := by
  by_cases h : 1 < r
  · have hl := Nat.le_pow_clog (b := 8) (by decide) r
    have hu := Nat.pow_pred_clog_lt_self 8 h
    cases e : Nat.clog 8 r with
    | zero => simp [e] at hl; omega
    | succ n =>
      rw [e, Nat.pred_succ] at hu
      rw [e] at hl
      refine ⟨n+1, by omega, hl, ?_⟩
      rw [pow_succ]
      omega
  · exact ⟨1, le_rfl, by omega, by omega⟩

/-- Point evaluations at powers of eight give the required code for
every positive dimension, losing a factor of at most eight in rate. -/
theorem field64Squares_of_evaluation (ev : HasTowerEvaluations) : HasField64Squares := by
  obtain ⟨K, _, _, _, hK, E⟩ := ev
  refine ⟨K, inferInstance, inferInstance, inferInstance, hK, ?_⟩
  intro r hr
  obtain ⟨i, hi, hl, hu⟩ := tower_scale r hr
  obtain ⟨R, _, _, ⟨T⟩⟩ := E i hi
  exact ⟨6 * 8^i, by omega, T.square (by omega) hl⟩

end Cslib.Communication.Hierarchy.AM
