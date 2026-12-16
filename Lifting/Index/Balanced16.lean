/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- Adapted for the standalone Lifting package.

public import CslibFrontier.Init
public import Lifting.Index.BalancedCorrelation
public import Lifting.Index.RealProtocol
public import CslibFrontier.Computability.Communication.Protocol
import CslibFrontier.Computability.Communication.Operations
import Lifting.Index.ComparisonSplit
import Lifting.Index.MaskTable
import Lifting.Index.PromiseColumns
import Lifting.Index.TripleRows

/-!
# Lifting from eight to sixteen balanced addresses

For a promise search relation on a finite Boolean cube, let `B_q` replace a
bit by the question whether Alice's address belongs to Bob's set of exactly
`q / 2` letters. Every depth-`c` real comparison tree for the lift by `B₁₆`
gives a deterministic protocol of depth at most `3253 * c` for the lift by `B₈`.

The four address bits serve two purposes. On a fixed set `I` we encode three
bits, leaving one free. On the complement we use two bits as data and two as
a shared mask. Both choices give balanced tables. The one-sided hitting lemma
finds a witness for every completion in a single rectangle of constant output.

## Main results

* `exists_balanced16_rectangle` places every completion in one rectangle at a
  single leaf of the comparison protocol, even if labels repeat.
* `exists_balanced16_core` fixes the set of coordinates and gives simultaneous
  witnesses for all completions, with the same protocol output.
* `exists_balanced16_protocol` transfers correctness for any output relation.
  To encode a promise on the logical string, allow every answer off the promise.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.Logic.PL.StabbingPlanes

variable {ι Z : Type*}

private noncomputable def largeCode : (Fin 4 → Bool) ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    decide)

private noncomputable def smallCode : (Fin 3 → Bool) ≃ Fin 8 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    decide)

private noncomputable def largeAddress (a : ι × Fin 4 → Bool) (i : ι) : Fin 16 :=
  largeCode fun j => a (i, j)

private noncomputable def translate [DecidableEq ι] (I : Finset ι) (s : ι → Fin 4)
    (w : ι × Fin 4 → Bool) (y : I → BalancedTable (Fin 8)) (b : ι → Probe)
    (i : ι) : BalancedTable (Fin 16) :=
  if h : i ∈ I then broadcastTable largeCode smallCode (s i) (fun d => w (i, d)) (y ⟨i, h⟩)
  else maskTable largeCode (b i)

private theorem translate_correct [DecidableEq ι] (I : Finset ι) (s : ι → Fin 4)
    (w : ι × Fin 4 → Bool) (x : I → Fin 8) (y : I → BalancedTable (Fin 8))
    (z : ι → Bool) (hz : ∀ i : I, z i = decide (x i ∈ (y i).val))
    (a r : ι × Fin 4 → Bool) (b : ι → Probe)
    (hin : ∀ (i : I) (d : Fin 3), a (i.val, (s i.val).succAbove d) =
      (w (i.val, (s i.val).succAbove d) ^^ smallCode.symm (x i) d))
    (hout : ∀ i ∉ I, ∀ d, a (i, d) = r (i, d))
    (hread : ∀ i, (maskRead ((b i).1, (b i).2.1) (fun j => r (i, j)) ^^ (b i).2.2) = z i)
    (i : ι) : decide (largeAddress a i ∈ (translate I s w y b i).val) = z i := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, largeAddress, translate]
  by_cases hi : i ∈ I
  · have h : (fun d => w (i, (s i).succAbove d) ^^ a (i, (s i).succAbove d)) =
        smallCode.symm (x ⟨i, hi⟩) := by
      funext d
      simp [hin ⟨i, hi⟩ d]
    rw [dite_eq_left hi, mem_broadcastTable, h, smallCode.apply_symm_apply]
    rw [show z i = _ from hz ⟨i, hi⟩, decide_eq_true_eq]
  · rw [dite_eq_right hi, mem_maskTable]
    simp only [hout i hi, hread]

private theorem realize_string (z : ι → Bool) :
    ∃ (a : ι → Fin 16) (b : ι → BalancedTable (Fin 16)),
      ∀ i, decide (a i ∈ (b i).val) = z i := by
  let t : BalancedTable (Fin 16) := ⟨{0,1,2,3,4,5,6,7}, by decide⟩
  refine ⟨fun i => if z i then 0 else 8, fun _ => t, fun i => ?_⟩
  change decide ((if z i then (0 : Fin 16) else 8) ∈ t.val) = z i
  cases z i <;> decide

variable [Finite ι]

/-- The sequence of comparison outcomes, with true for the strict branch.
The path identifies the leaf even if distinct leaves share a label. -/
@[expose] noncomputable def comparisonPath {X Y : Type*} :
    RealProtocol X Y Z → X → Y → List Bool
  | .output _, _, _ => []
  | .query a b l r, x, y =>
      if a x < b y then true :: comparisonPath l x y else false :: comparisonPath r x y

private theorem trace_protocol {X Y : Type*} (p : RealProtocol X Y Z) :
    ∃ t : RealProtocol X Y (Z × List Bool), t.depth = p.depth ∧
      ∀ x y, t.run x y = (p.run x y, comparisonPath p x y) := by
  induction p with
  | output z => exact ⟨.output (z, []), rfl, fun _ _ => rfl⟩
  | query a b l r ihl ihr =>
    obtain ⟨l', hl, el⟩ := ihl
    obtain ⟨r', hr, er⟩ := ihr
    refine ⟨.query a b (l'.map fun t => (t.1, true :: t.2))
      (r'.map fun t => (t.1, false :: t.2)), ?_, fun x y => ?_⟩
    · simp only [RealProtocol.depth, RealProtocol.depth_map, hl, hr]
    · simp only [RealProtocol.run, comparisonPath, RealProtocol.run_map, el, er]
      split <;> rfl

-- First keep the entire rectangle on which the output is fixed. We will apply
-- this to a protocol labelled by both its answer and its comparison path.
private theorem exists_output_rectangle
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z) :
    ∃ I : Finset ι, I.card ≤ 2 ^ (2833 * p.depth) ∧
      ∃ q : Protocol (I → Fin 8) (I → BalancedTable (Fin 8)) Z,
        q.depth ≤ 3253 * p.depth ∧
        ∀ x y, ∃ (A : Set (ι → Fin 16)) (B : Set (ι → BalancedTable (Fin 16))),
          (∀ a ∈ A, ∀ b ∈ B, p.run a b = q.run x y) ∧
          ∀ z : ι → Bool, (∀ i : I, z i = decide (x i ∈ (y i).val)) →
            ∃ a ∈ A, ∃ b ∈ B, ∀ i, decide (a i ∈ (b i).val) = z i := by
  classical
  let := Fintype.ofFinite ι
  by_cases h : p.depth = 0
  · obtain ⟨label, rfl⟩ : ∃ label, p = .output label := by
      cases p with
      | output label => exact ⟨label, rfl⟩
      | query => simp [RealProtocol.depth] at h
    refine ⟨∅, by simp, .output label, Nat.zero_le _, fun _ _ =>
      ⟨Set.univ, Set.univ, fun _ _ _ _ => rfl, fun z _ => ?_⟩⟩
    obtain ⟨a, b, hb⟩ := realize_string z
    exact ⟨a, Set.mem_univ _, b, Set.mem_univ _, hb⟩
  let c := p.depth
  let j := 210 * c
  let X := (ι × Fin 4 → Bool) × Fin (2 ^ j)
  let Y := ((ι → Probe) → ι → BalancedTable (Fin 16)) × (ι → Probe)
  let P := p.comap (fun a : X => largeAddress a.1) (fun y : Y => y.1 y.2)
  have hj : 2 ^ j ∣ #(univ : Finset X) := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.dvd_mul_left _ _
  have hc : P.depth ≤ c := (p.depth_comap _ _).trans_le le_rfl
  obtain ⟨L, H, q, hl, hL, hH, hq, hrun⟩ := exists_balanced_comparison_split P hc univ hj
  simp only [card_univ] at hL
  obtain ⟨I, s, w, hcost, hrows⟩ :=
    exists_triple_rows (Nat.pos_of_ne_zero h) rfl L H hl hL hH
  let bits (x : I → Fin 8) (v : I × Fin 3) := smallCode.symm (x v.1) v.2
  choose k S hs using fun x => hrows (bits x)
  let tables (l : Fin (I.card * 3 + 1)) := translate I (s l) (w l)
  let Q (l) := q.comap S (fun y => probeColumns (tables l y))
  obtain ⟨R, hR, hr⟩ := Protocol.exists_aliceSelect k Q (d := 2 * j)
    (fun _ => by simpa only [Q, Protocol.depth_comap] using hq)
  refine ⟨I, ?_, R, ?_, fun x y => ?_⟩
  · have hcard := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hcost
    omega
  · rw [Fintype.card_fin] at hR
    change R.depth ≤ 3253 * c
    unfold j at hR
    omega
  · let table := tables (k x) y
    obtain ⟨T, hT, W, _, _, hw, hwc, hd, hrect⟩ :=
      hrun (S x) (subset_univ _) (hs x).1 (hs x).2.1 (probeColumns table)
        (card_probeColumns_pos table)
    obtain ⟨f, hf, hsmall, hsupp⟩ := (hs x).2.2 T hT hd
    refine ⟨{a | ∃ u ∈ T, largeAddress u.1 = a}, {b | ∃ v, (table, v) ∈ W ∧ table v = b},
      ?_, fun z hz => ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hr]
      simpa only [P, Q, table, RealProtocol.run_comap, Protocol.run_comap] using
        hrect a ha (table, b) hb
    · obtain ⟨r, b, hfpos, hb, hprobe⟩ := exists_mask_hit f hf table W hw hwc hsmall z
      obtain ⟨a, ha, hin, hout⟩ := hsupp r hfpos
      exact ⟨largeAddress a.1, ⟨a, ha, rfl⟩, table b, ⟨b, hb, rfl⟩,
        translate_correct I _ _ x y z hz a.1 r b hin hout hprobe⟩

/-- For each small input, a single rectangle reaches a single leaf and covers
every completion of the lookup bits on the fixed coordinates. -/
theorem exists_balanced16_rectangle
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z) :
    ∃ I : Finset ι, I.card ≤ 2 ^ (2833 * p.depth) ∧
      ∃ q : Protocol (I → Fin 8) (I → BalancedTable (Fin 8)) Z,
        q.depth ≤ 3253 * p.depth ∧
        ∀ x y, ∃ (A : Set (ι → Fin 16)) (B : Set (ι → BalancedTable (Fin 16))) (path : List Bool),
          (∀ a ∈ A, ∀ b ∈ B, p.run a b = q.run x y ∧ comparisonPath p a b = path) ∧
          ∀ z : ι → Bool, (∀ i : I, z i = decide (x i ∈ (y i).val)) →
            ∃ a ∈ A, ∃ b ∈ B, ∀ i, decide (a i ∈ (b i).val) = z i := by
  obtain ⟨t, ht, hrun⟩ := trace_protocol p
  obtain ⟨I, hI, q, hq, hr⟩ := exists_output_rectangle t
  rw [ht] at hI hq
  refine ⟨I, hI, q.map Prod.fst, by rwa [Protocol.depth_map], fun x y => ?_⟩
  obtain ⟨A, B, hab, hcover⟩ := hr x y
  refine ⟨A, B, (q.run x y).2, fun a ha b hb => ?_, hcover⟩
  have h := (hrun a b).symm.trans (hab a ha b hb)
  rw [Protocol.run_map]
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The smaller bit protocol needs only a fixed set of coordinates, independent of
both inputs. For every completion, some pair of larger inputs realizes exactly that
logical string with the very same answer. No correctness assumption is needed. -/
theorem exists_balanced16_core
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z) :
    ∃ I : Finset ι, I.card ≤ 2 ^ (2833 * p.depth) ∧
      ∃ q : Protocol (I → Fin 8) (I → BalancedTable (Fin 8)) Z,
        q.depth ≤ 3253 * p.depth ∧
        ∀ x y (z : ι → Bool), (∀ i : I, z i = decide (x i ∈ (y i).val)) →
          ∃ (a : ι → Fin 16) (b : ι → BalancedTable (Fin 16)),
            (∀ i, decide (a i ∈ (b i).val) = z i) ∧ p.run a b = q.run x y := by
  obtain ⟨I, hI, q, hq, hr⟩ := exists_balanced16_rectangle p
  refine ⟨I, hI, q, hq, fun x y z hz => ?_⟩
  obtain ⟨A, B, _, hab, hcover⟩ := hr x y
  obtain ⟨a, ha, b, hb, hz'⟩ := hcover z hz
  exact ⟨a, b, hz', (hab a ha b hb).1⟩

/-- For every promise relation, the deterministic bit complexity of its balanced
eight-letter lift is at most 3253 times the real comparison complexity of its
balanced sixteen-letter lift. This protocol conversion has no additive cost. -/
theorem exists_balanced16_protocol (r : (ι → Bool) → Z → Prop)
    (p : RealProtocol (ι → Fin 16) (ι → BalancedTable (Fin 16)) Z)
    (hp : ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (p.run x y)) :
    ∃ q : Protocol (ι → Fin 8) (ι → BalancedTable (Fin 8)) Z,
      q.depth ≤ 3253 * p.depth ∧
      ∀ x y, r (fun i => decide (x i ∈ (y i).val)) (q.run x y) := by
  obtain ⟨I, _, q, hd, hq⟩ := exists_balanced16_core p
  refine ⟨q.comap (fun x i => x i.val) (fun y i => y i.val), ?_, fun x y => ?_⟩
  · rwa [Protocol.depth_comap]
  · obtain ⟨a, b, hb, he⟩ := hq (fun i => x i.val) (fun i => y i.val)
      (fun i => decide (x i ∈ (y i).val)) (fun _ => rfl)
    rw [Protocol.run_comap, ← he, ← funext hb]
    exact hp a b

end Cslib.Communication.Lifting
