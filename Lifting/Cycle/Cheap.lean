module

public import Lifting.Cycle.Ball
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import CslibFrontier.Computability.Communication.Protocol

/-!
# Communication upper bound for separable XOR gadgets

Each party sends a sign followed by the index of a Walsh row. The pair of
messages labels the leaf. This gives depth at most `4*k+2` against the
field-independent degree lower bound `2^k` for the same relation.
-/

@[expose] public section
namespace AlgebraicCycle
open Cslib.Communication

/-- A two-message protocol on the original input alphabets, allowing
arbitrary local preprocessing functions `a` and `b`. -/
theorem cheap {X Y : Type*} {g : X → Y → Bool} {a : X → Bool} {b : Y → Bool}
    (hf : ∀ x y, g x y = (a x ^^ b y)) (k : ℕ) :
    ∃ p : Protocol (WalshIdx k → X) (WalshIdx k → Y) (WalshMsg k × WalshMsg k),
      p.depth ≤ 4*k+2 ∧ ∀ x y, ball k (fun i => g (x i) (y i)) (p.run x y) := by
  let pack (m : WalshMsg k) : Cslib.BitString (2*k+1) := Fin.cons m.2 m.1
  let unpack (s : Cslib.BitString (2*k+1)) : WalshMsg k := (Fin.tail s, s 0)
  have unpack_pack (m : WalshMsg k) : unpack (pack m) = m := by
    simp [pack, unpack]
  refine ⟨Protocol.aliceSend (2*k+1) (fun x => pack (code fun i => a (x i))) fun s =>
    Protocol.bobSend (2*k+1) (fun y => pack (code fun i => b (y i))) fun t =>
    Protocol.output (unpack s, unpack t), ?_, ?_⟩
  · rw [show 4*k+2 = (2*k+1) + ((2*k+1) + 0) by omega]
    exact Protocol.depth_aliceSend_le fun _ =>
      Protocol.depth_bobSend_le fun _ => le_rfl
  · intro x y
    simp only [Protocol.run_aliceSend, Protocol.run_bobSend, Protocol.run_output,
      unpack_pack, hf]
    exact code_far (fun i => a (x i)) (fun i => b (y i))

/-- Every positive linear lifting constant fails somewhere in the family. -/
theorem growth (c : ℝ) (hc : 0 < c) : ∃ k : ℕ, 4*(k : ℝ)+2 < c * (2:ℝ)^k := by
  obtain ⟨n, hn⟩ := exists_nat_gt (6/c)
  let k := n + 4
  have hk : 4 ≤ k := by omega
  have hs : k^2 ≤ 2^k := by
    clear_value k
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ 2 j]
      nlinarith
  have hk' : 4 ≤ (k : ℝ) := by exact_mod_cast hk
  have hck : 6 < (k : ℝ) * c := by
    apply (div_lt_iff₀ hc).mp
    exact hn.trans_le (by exact_mod_cast show n ≤ k by omega)
  refine ⟨k, ?_⟩
  calc
    4*(k : ℝ)+2 ≤ 6*k := by linarith
    _ < ((k : ℝ)*c)*k := mul_lt_mul_of_pos_right hck (by linarith)
    _ = c * (k : ℝ)^2 := by ring
    _ ≤ c * (2:ℝ)^k := mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hc.le

end AlgebraicCycle
