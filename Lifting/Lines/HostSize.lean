/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Lifting.Lines.HostGraph
public import Lifting.Lines.Split
public import Mathlib.Data.Nat.Log

/-!
# Size of the bounded-degree End of Line host

The original host uses one external vertex per address and one vertex per
address, layer, and lane. Splitting adds two chains per vertex, each of
length linear in the address length. Thus the cost per address is cubic
in the address length, and at most cubic in the logarithm of the host size.
-/
public section

namespace Cslib.Communication.Lifting.Lines.Host

abbrev TotalNode (n : ℕ) := Split.Node (Vertex n) (2 * (8 * n + 1) + 1)
abbrev TotalWire (n : ℕ) := Split.Wire (Edge n) (Vertex n) (2 * (8 * n + 1) + 1)

theorem size_nodes (n : ℕ) :
    Fintype.card (TotalNode n) = (n * (8 * n + 1) + 1) * 2^n * (1 + 2 * (2 * (8 * n + 1) + 1)) := by
  unfold TotalNode
  rw [Split.card_node, card_vertex]

/-- A source and its outgoing port determine the original edge. The remaining
wires are the chain links and loops, two per port. -/
theorem size_wires (n : ℕ) :
    Fintype.card (TotalWire n) ≤ 3 * Fintype.card (TotalNode n) := by
  have h : Function.Injective (fun e : Edge n => (src e, outPort e)) :=
    fun e e' he => outPort_inj e e' (Prod.mk.inj he).1 (Prod.mk.inj he).2
  have bound := Fintype.card_le_of_injective _ h
  rw [Fintype.card_prod, Fintype.card_fin] at bound
  unfold TotalWire TotalNode
  rw [Split.card_wire, Split.card_node]
  grind

theorem size_lower (n : ℕ) : 2^n ≤ Fintype.card (TotalNode n) := by
  rw [size_nodes]
  exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (by omega))

theorem near_linear (n : ℕ) :
    Fintype.card (TotalNode n) ≤ 500 * (Nat.log 2 (Fintype.card (TotalNode n)) + 1)^3 * 2^n := by
  have hn := Nat.le_log_of_pow_le (by decide : 1 < 2) (size_lower n)
  calc
    _ ≤ 500 * (n + 1)^3 * 2^n := by
      rw [size_nodes]
      grind
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 3))

end Cslib.Communication.Lifting.Lines.Host
