/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- Adapted for the standalone Lifting package.

public import Lifting.Index.MaskLocal
public import Lifting.Index.BalancedCorrelation
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Balanced tables on four-bit addresses

A three-bit lookup ignores the free position, so every address of the smaller
table has two preimages. For a masked probe, flipping both side bits negates
the result and leaves the common mask unchanged. Each construction therefore
yields a balanced table on sixteen letters.
-/

public section

namespace Cslib.Communication.Lifting

open Finset

variable (e : (Fin 4 → Bool) ≃ Fin 16) (d : (Fin 3 → Bool) ≃ Fin 8)

/-- Translate the address by the offset and split off its free position. -/
private def splitWord (s : Fin 4) (w : Fin 4 → Bool) : (Fin 4 → Bool) ≃ Bool × Fin 8 :=
  let shift (x : Fin 4 → Bool) (i : Fin 4) := w i ^^ x i
  have h : Function.Involutive shift := by
    intro x
    funext i
    simp [shift]
  (h.toPerm shift).trans (((Fin.insertNthEquiv (fun _ => Bool) s).symm).trans
    ((Equiv.refl Bool).prodCongr d))

/-- Extend a table on eight letters to sixteen by duplicating each entry
across the two possible values at the free position `s`. -/
noncomputable def broadcastTable (s : Fin 4) (w : Fin 4 → Bool) (Y : BalancedTable (Fin 8)) :
    BalancedTable (Fin 16) :=
  ⟨(univ ×ˢ Y.val).map (((splitWord d s w).symm.trans e).toEmbedding), by
    rw [card_map, card_product, card_univ, Fintype.card_bool, Fintype.card_fin 16]
    have h := Y.property.trans (Fintype.card_fin 8)
    omega⟩

/-- A broadcast lookup reads exactly the three translated bits outside `s`. -/
theorem mem_broadcastTable (s : Fin 4) (w : Fin 4 → Bool) (Y : BalancedTable (Fin 8))
    (x : Fin 4 → Bool) :
    e x ∈ (broadcastTable e d s w Y).val ↔
      d (fun j => w (s.succAbove j) ^^ x (s.succAbove j)) ∈ Y.val := by
  simp only [broadcastTable, mem_map_equiv, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
    Equiv.symm_symm, mem_product, mem_univ, true_and]
  rfl

private def flipSides (x : Fin 4 → Bool) (i : Fin 4) : Bool :=
  if i = 0 ∨ i = 1 then !x i else x i

private theorem flipSides_involutive : Function.Involutive flipSides := by
  intro x
  funext i
  unfold flipSides
  split <;> simp

private theorem maskRead_flipSides (p : Bool × Fin 4) (x : Fin 4 → Bool) :
    maskRead p (flipSides x) = !maskRead p x := by
  have h : maskRest (flipSides x) = maskRest x := by
    apply Fin.ext
    simp [maskRest, flipSides]
  rw [maskRead, h, maskRead]
  rcases p with ⟨b, j⟩
  cases b <;> simp [flipSides]

private def maskOnes (p : Probe) : Finset (Fin 4 → Bool) :=
  {x | maskRead (p.1, p.2.1) x ^^ p.2.2 = true}

private theorem card_maskOnes (p : Probe) : #(maskOnes p) * 2 = 16 := by
  have h : #(maskOnes p) = #(maskOnes p)ᶜ := by
    refine card_equiv (flipSides_involutive.toPerm flipSides) fun x => ?_
    rcases p with ⟨side, j, bit⟩
    cases bit <;> simp [maskOnes, maskRead_flipSides]
  rw [card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  omega

/-- Encode a probe by the balanced table of addresses where its masked bit
differs from the bit carried by the probe. -/
noncomputable def maskTable (p : Probe) : BalancedTable (Fin 16) :=
  ⟨(maskOnes p).map e.toEmbedding, by rw [card_map, card_maskOnes, Fintype.card_fin]⟩

/-- A masked table reads the indicated side with its specified coefficient and offset. -/
theorem mem_maskTable (p : Probe) (x : Fin 4 → Bool) :
    e x ∈ (maskTable e p).val ↔
      (let (side, j, b) := p
       (maskRead (side, j) x ^^ b) = true) := by
  rcases p with ⟨side, j, b⟩
  simp [maskTable, maskOnes]

/-! The tree and DAG simulations use the same encoding of both parties' inputs. -/
namespace BalancedEncoding

variable {ι : Type*}

@[expose] noncomputable def largeCode : (Fin 4 → Bool) ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    decide)

@[expose] noncomputable def smallCode : (Fin 3 → Bool) ≃ Fin 8 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    decide)

@[expose] noncomputable def largeAddress (a : ι × Fin 4 → Bool) (i : ι) : Fin 16 :=
  largeCode fun j => a (i, j)

/-- Bob's table broadcasts on the public coordinates and uses a probe elsewhere. -/
@[expose] noncomputable def translate [DecidableEq ι] (I : Finset ι) (s : ι → Fin 4)
    (w : ι × Fin 4 → Bool) (y : I → BalancedTable (Fin 8)) (b : ι → Probe)
    (i : ι) : BalancedTable (Fin 16) :=
  if h : i ∈ I then broadcastTable largeCode smallCode (s i) (fun d => w (i, d)) (y ⟨i, h⟩)
  else maskTable largeCode (b i)

/-- Broadcast the requested bits on the public coordinates and realize the
remaining target bits by masked probes. -/
theorem translate_correct [DecidableEq ι] (I : Finset ι) (s : ι → Fin 4)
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

end BalancedEncoding

end Cslib.Communication.Lifting
