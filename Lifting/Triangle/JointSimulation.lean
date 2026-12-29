module

public import Lifting.Triangle.JointModel
public import Lifting.Triangle.JointSplit
public import Lifting.Triangle.JointRound
public import Lifting.Triangle.JointBudget
public import Lifting.Triangle.JointCompile

@[expose] public section

/-!
# Simultaneous simulation from a common representative lemma

The seed is sent again at the start of each block. This allows the
bit protocol for a vertex to run on the entire smaller product. A jump
transcript can thus be shared independently of how the vertex was reached.
Its extra cost is linear in the number of comparisons in a full block.
-/

namespace TriangleLift
open Finset Cslib.Communication Cslib.Logic.PL.StabbingPlanes

variable {X Y Z J : Type} {U W : J → Type} {s b h k : ℕ}
    {R : X → Y → Z → Prop} {Q : ∀ i, U i → W i → Z → Prop} {ok : J → Prop}

/-- When there are at least k comparisons available, the local trees can
be simulated in blocks of k to 2k comparisons. No bound on the number of
paths entering a vertex is required. -/
theorem simulate_joint [Fintype X] [DecidableEq X] [DecidableEq Y] [Nonempty Z]
    (P : ComparisonDAG R s b h) (hk : 1 ≤ k) (hs : s ≤ 2^k) (hb : b ≤ k) (hh : k ≤ h)
    (hdiv : 2^(210*(3*k)) ∣ Fintype.card X)
    (hne : ∀ i, Nonempty (U i)) (reps : Representatives R Q ok (3*k)) :
    ∃ i, ok i ∧ JointRect (Q i) (2^(19521*k)) (19520*h) := by
  choose p hp valid using P.blocks hk hb
  obtain ⟨i,N,seed,S,V,hi,hS,hV,simulate⟩ := split_blocks p hp hs hdiv hne reps
  -- The column pool depends on the index sent by Alice.
  choose A E ha using fun x => reserve P.a (S x) hs (hS x)
  choose B F hb' using fun n y =>
    reserve (fun v y => -P.b v y) (V n y) hs (hV n y)
  let D (v : Fin s) (x : U i) (y : W i) := -B (seed x) y v ≤ A x v
  have hroot (x y) : D P.root x y := by
    have h₁ := (ha x P.root).2.2.2.2 0 P.row
    have h₂ := (hb' (seed x) y P.root).2.2.2.2 0 (fun t => by rw [P.col, neg_zero])
    unfold D
    rw [h₁, h₂, neg_zero]
  choose q hq run using fun v =>
    simulate v (fun x => E x v) (fun n y => F n y v)
      (fun x => (ha x v).1) (fun x => (ha x v).2.1)
      (fun n y => (hb' n y v).1) (fun n y => (hb' n y v).2.1)
  refine ⟨i,hi,JointRect.mono (compile_blocks D P.ht P.root hroot q hq hk ?_)
    (block_size hk hs) (block_depth hk hh P.hroot)⟩
  intro v x y
  obtain ⟨⟨a,ha',t,ht,heq⟩,hit⟩ := run v x y
  have onPair := valid v a t
  rw [heq] at onPair
  cases result : (q v).run x y with
  | none =>
    rw [result] at onPair
    -- Every pair in the reserve belongs to the initial triangle on D.
    intro inside
    have left := (ha x v).2.2.1 a ha'
    have right := (hb' (seed x) y v).2.2.1 t ht
    exact onPair ((le_neg.mp right).trans (inside.trans left))
  | some out =>
    cases out with
    | inl z =>
      -- A single witness is insufficient here. Use the complete rectangle.
      apply hit z
      intro a' t' eq
      have good := valid v a' t'
      rw [eq, result] at good
      exact good
    | inr w =>
      -- The earlier deletions make one witness sufficient for a jump.
      rw [result] at onPair
      obtain ⟨htri,lt,cost⟩ := onPair
      have left := (ha x v).2.2.2.1 w lt a ha'
      have right := (hb' (seed x) y v).2.2.2.1 w lt t ht
      exact ⟨(neg_le.mp right).trans (htri.trans left), lt, cost⟩

end TriangleLift
