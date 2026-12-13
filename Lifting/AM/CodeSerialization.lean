/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/
module

public import Lifting.AM.CodeField

/-!
# From the 64-element square code to binary mismatch tests

Each symbol becomes a block of 36 bits. Decoding is additive and recovers
coordinatewise field products. Distinct systematic outputs imply distinct
decoded codewords, so each of their differing symbols costs at least one
differing bit. The binary decoder can have a kernel on the rest of the span.
-/

@[expose] public noncomputable section

namespace Cslib.Communication.Hierarchy.AM

open Finset
open scoped Classical

/-- The systematic field code and the distance bound on its square. -/
structure FieldSquareCode (K : Type) [Field K] (r L : ℕ) where
  encode : (Fin r → K) → Fin L → K
  pos : Fin r → Fin L
  systematic : ∀ u i, encode u (pos i) = u i
  carrier : Set (Fin L → K)
  zero_mem : 0 ∈ carrier
  add_mem : ∀ {u v}, u ∈ carrier → v ∈ carrier → u + v ∈ carrier
  mul_mem : ∀ u v, encode u * encode v ∈ carrier
  distance : ∀ {u v}, u ∈ carrier → v ∈ carrier → u ≠ v →
    L ≤ 3 * (univ.filter fun i => u i ≠ v i).card

/-- External coding input. A field of order 64 admits systematic encoders
of every positive dimension with rate at least 1/48 whose coordinatewise
products lie in an additive code of relative distance at least 1/3. -/
def HasField64Squares : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Fintype K), Fintype.card K = 64 ∧
    ∀ r : ℕ, 0 < r → ∃ L, L ≤ 48 * r ∧ Nonempty (FieldSquareCode K r L)

namespace FieldSquareCode

variable {K : Type} [Field K] [CharP K 2] {r L : ℕ}
    (C : FieldSquareCode K r L) (P : BinaryProduct K)

private def scalars (x : Word r) : Fin r → K := fun i => bitMap K (x i)

private def send (x : Word r) : Word (L*36) := fun i =>
  let jk := (finProdFinEquiv (m := L) (n := 36)).symm i
  P.enc (C.encode (scalars x) jk.1) jk.2

private def location (i : Fin r) : Fin (L*36) :=
  finProdFinEquiv (C.pos i, P.coord)

private def recover (w : Word (L*36)) (j : Fin L) : K :=
  P.dec fun k => w (finProdFinEquiv (j, k))

private theorem send_pos (x : Word r) (i : Fin r) :
    C.send P x (C.location P i) = x i := by
  simp [send, location, C.systematic, scalars, P.systematic]

private theorem recover_add (u v : Word (L*36)) :
    recover P (u + v) = recover P u + recover P v := by
  funext j
  exact map_add P.dec (fun k => u (finProdFinEquiv (j, k)))
    (fun k => v (finProdFinEquiv (j, k)))

private theorem recover_mul (x y : Word r) :
    recover P (C.send P x * C.send P y) =
    C.encode (scalars x) * C.encode (scalars y) := by
  funext j
  simp only [recover, send, Pi.mul_apply, Equiv.symm_apply_apply]
  exact P.mul (C.encode (scalars x) j) (C.encode (scalars y) j)

private theorem recover_dist (u v : Word (L*36)) :
    (univ.filter fun i => recover P u i ≠ recover P v i).card ≤
      (univ.filter fun i => u i ≠ v i).card := by
  let e := finProdFinEquiv (m := L) (n := 36)
  let diff := univ.filter fun i => u i ≠ v i
  refine le_trans (b := (diff.image (fun j => (e.symm j).1)).card)
    (card_le_card ?_) card_image_le
  intro i hi
  have hn : ∃ k, u (e (i,k)) ≠ v (e (i,k)) := by
    by_contra! h
    exact (mem_filter.mp hi).2 (congrArg P.dec (funext h))
  obtain ⟨k, hk⟩ := hn
  exact mem_image.mpr ⟨e (i,k), mem_filter.mpr ⟨mem_univ _, hk⟩, by simp⟩

/-- For field codewords built from binary messages, the systematic symbols of
a product are binary scalars. This property is preserved under addition. -/
private def valid (u : Word (L*36)) : Prop :=
  recover P u ∈ C.carrier ∧ ∀ i, recover P u (C.pos i) = bitMap K (u (C.location P i))

private theorem valid_add {u v : Word (L*36)}
    (hu : C.valid P u) (hv : C.valid P v) : C.valid P (u + v) := by
  unfold valid
  rw [recover_add]
  exact ⟨C.add_mem hu.1 hv.1, fun i => by simp only [Pi.add_apply, hu.2, hv.2, map_add]⟩

private theorem valid_mul (x y : Word r) : C.valid P (C.send P x * C.send P y) := by
  unfold valid
  rw [recover_mul]
  exact ⟨C.mul_mem _ _, fun i => by simp only [Pi.mul_apply, C.systematic, scalars, send_pos,
    map_mul]⟩

private theorem valid_dist {u v : Word (L*36)} (hu : C.valid P u) (hv : C.valid P v)
    (hd : ∃ i, u (C.location P i) ≠ v (C.location P i)) :
    L * 36 ≤ 108 * (univ.filter fun i => u i ≠ v i).card := by
  have hne : recover P u ≠ recover P v := by
    obtain ⟨i, h⟩ := hd
    intro he
    apply h
    apply bitMap_injective (K := K)
    rw [← hu.2 i, ← hv.2 i, he]
  have h := (C.distance hu.1 hv.1 hne).trans (Nat.mul_le_mul_left 3 (recover_dist P u v))
  omega

/-- Binary code derived from a field code using a 36-bit symbol map. -/
private def binary : SquareCode r (L*36) 108 where
  encode := C.send P
  pos := C.location P
  systematic := C.send_pos P
  carrier := {u | C.valid P u}
  zero_mem := by
    have z : recover P (0 : Word (L*36)) = 0 := by
      funext _
      exact map_zero P.dec
    change C.valid P 0
    unfold valid
    rw [z]
    exact ⟨C.zero_mem, by simp⟩
  add_mem := C.valid_add P
  mul_mem := C.valid_mul P
  distance := C.valid_dist P

end FieldSquareCode

/-- It suffices to supply the systematic field code. The cost of serialization
is a factor of 36 in length and in the inverse relative distance. -/
theorem goodSquares_of_field64 (codes : HasField64Squares) : GoodSquares 1728 108 := by
  obtain ⟨K, fK, cK, tK, card, codes⟩ := codes
  obtain ⟨P⟩ := BinaryProduct.exists_of_card card
  intro r hr
  obtain ⟨L, hL, ⟨C⟩⟩ := codes r hr
  exact ⟨L*36, by omega, ⟨C.binary P⟩⟩

end Cslib.Communication.Hierarchy.AM
