module

public import Lifting.Triangle.Balanced
public import Lifting.Triangle.JointSimulation
public import Lifting.Triangle.JointRouting
public import Lifting.Index.Balanced16

@[expose] public section

/-!
# Simultaneous size and depth simulation for balanced Index

Theorem 1.4 of *Lifting to Real Communication and Triangle DAGs with
Constant-Size Gadgets*. The main statement is `balanced16_joint_supported`.
A single coordinate set works for every vertex and every input. Each
sink is correct on every completion outside that set. Dropping the
completion guarantee gives `balanced16_joint`. Taking one comparison per
vertex gives `balanced16_triangle_joint`.

The constants use the existing Lean estimates for balanced Index, with
one seed transmission per block. Only the asymptotic bounds are claimed
to match the paper.
-/

namespace TriangleLift

open Finset Cslib.Communication Cslib.Communication.Lifting
open scoped Classical

variable {ι Z : Type} [Fintype ι] [DecidableEq ι]
    {R : (ι → Bool) → Z → Prop} {s b h k : ℕ}

/-- The block-width formulation. When h is smaller than the block width
we can afford the entire unfolded protocol, including at depth zero.
Thus unused vertices and unconditional jumps need no pruning. -/
theorem balanced16_joint_blocks (P : ComparisonDAG (balanced 16 R) s b h)
    (hk : 1 ≤ k) (hs : s ≤ 2^k) (hb : b ≤ k) :
    ∃ I : Finset ι, I.card ≤ 2^(8499*k) ∧
      JointRect (completions R I) (2^(19521*k)) (19520*h) := by
  obtain ⟨p,hp,correct⟩ := P.unfold_tree
  by_cases hh : k ≤ h
  · obtain ⟨X,Y,fx,dx,f,g,hdiv,reps⟩ :=
      balanced16_representatives R (c := 3*k) (by omega)
    have : Nonempty (BalancedTable (Fin 16)) :=
      nonempty_balancedTable (by rw [Fintype.card_fin]; exact ⟨8,rfl⟩)
    have : Nonempty Z := ⟨p.run (fun _ => 0) (fun _ => Classical.arbitrary _)⟩
    obtain ⟨I,hI,dag⟩ := simulate_joint (P.comap f g) hk hs hb hh hdiv
      (fun _ => ⟨fun _ => 0⟩) reps
    refine ⟨I,?_,dag⟩
    rw [show 8499*k = 2833*(3*k) by omega]
    omega
  · obtain ⟨I,hI,q,hq,realize⟩ := exists_balanced16_core p
    have good (x y) : completions R I x y (q.run x y) := by
      intro z hz
      obtain ⟨a,t,code,out⟩ := realize x y z hz
      have valid := correct a t
      unfold balanced at valid
      rwa [funext code, out] at valid
    refine ⟨I, hI.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (JointRect.ofProtocol q good).mono ?_ (by omega)⟩
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- **Simultaneous size and depth simulation** with a fixed set of read
coordinates. Size is polynomial in s times 2^b, depth is linear in h
with no additive dependence on the number of input coordinates. -/
theorem balanced16_joint_supported (P : ComparisonDAG (balanced 16 R) s b h) :
    ∃ I : Finset ι, I.card ≤ (2*s*2^b)^8499 ∧
      JointRect (completions R I) ((2*s*2^b)^19521) (19520*h) := by
  let k := max 1 (max (Nat.clog 2 s) b)
  have hs : s ≤ 2^k := (Nat.le_pow_clog (by decide : 1 < 2) s).trans
    (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  obtain ⟨I,hI,dag⟩ := balanced16_joint_blocks (k := k) P (le_max_left _ _) hs
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have pos : 0 < s := Nat.zero_lt_of_lt P.root.isLt
  unfold k at hI dag
  refine ⟨I, Nat.le_trans hI ?_, dag.mono ?_ le_rfl⟩
  · generalize 8499 = n
    exact block_poly pos n
  · generalize 19521 = n
    exact block_poly pos n

/-- The same rectangle DAG witnesses both bounds on the smaller lift. -/
theorem balanced16_joint (P : ComparisonDAG (balanced 16 R) s b h) :
    JointRect (balanced 8 R) ((2*s*2^b)^19521) (19520*h) := by
  obtain ⟨I,_,dag⟩ := balanced16_joint_supported P
  refine dag.pull (fun x i => x i.val) (fun y i => y i.val) ?_
  intro box z valid
  exact ⟨z, fun x y hxy =>
    valid _ _ hxy (fun i => decide (x i ∈ (y i).val)) (fun _ => rfl)⟩

/-- Corollary 1.2. A size-s, depth-h triangle DAG gives one polynomial
size rectangle DAG of depth at most 19520h. -/
theorem balanced16_triangle_joint (P : TriangleDAG (balanced 16 R) s) (depth : P.HasDepth h) :
    JointRect (balanced 8 R) ((4*s)^19521) (19520*h) := by
  have eq : 2*s*2^1 = 4*s := by rw [pow_one]; omega
  simpa only [eq] using balanced16_joint (P.toComparison depth)

end TriangleLift
