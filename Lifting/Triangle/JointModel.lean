module

public import Lifting.Triangle.Simulation
public import Lifting.Index.RealProtocol
import all Lifting.Index.RealProtocol
import all Lifting.Index.Comap

@[expose] public section

/-!
# Comparison DAGs and batching

A vertex has a triangle domain and a local real protocol. A leaf can return an
answer or jump to an earlier vertex. Local depth and total comparison depth
are different parameters. A height certificate accounts for the entire path
to each leaf, including paths no input follows.

We expand each vertex until the first jump preceded by at least k comparisons.
Each surviving jump spends k units of height, even if different blocks use
different representatives of the input. The triangle test prepended to a
block certifies the answers on the whole product.
-/

namespace TriangleLift

open Cslib.Logic.PL.StabbingPlanes

variable {X Y Z U W : Type} {s b h k : ℕ} {R : X → Y → Z → Prop}

/-- The cost of a path is the number of comparisons plus the height of its
destination, if any. The parameter t counts comparisons already made. -/
def Within (ht : Fin s → ℕ) (v : Fin s) :
    RealProtocol X Y (Z ⊕ Fin s) → ℕ → Prop
  | .output (.inl _), t => t ≤ ht v
  | .output (.inr w), t => w < v ∧ ht w + t ≤ ht v
  | .query _ _ l r, t => Within ht v l (t+1) ∧ Within ht v r (t+1)

/-- A comparison DAG with a bound on the depth of each local tree and a
bound h on any syntactic path from the root. The entire triangle needs a
valid continuation. Zero-cost jumps are permitted since the vertex order
itself prevents cycles. -/
structure ComparisonDAG (R : X → Y → Z → Prop) (s localBound h : ℕ) where
  a : Fin s → X → ℝ
  b : Fin s → Y → ℝ
  root : Fin s
  row : ∀ x, a root x = 0
  col : ∀ y, b root y = 0
  ht : Fin s → ℕ
  hroot : ht root ≤ h
  tree : Fin s → RealProtocol X Y (Z ⊕ Fin s)
  localDepth : ∀ v, (tree v).depth ≤ localBound
  paths : ∀ v, Within ht v (tree v) 0
  correct : ∀ v x y, b v y ≤ a v x →
    Sum.elim (R x y) (fun w => b w y ≤ a w x) ((tree v).run x y)

namespace ComparisonDAG

private theorem depth_le {ht : Fin s → ℕ} {v : Fin s}
    (p : RealProtocol X Y (Z ⊕ Fin s)) {t : ℕ} (hp : Within ht v p t) :
    p.depth + t ≤ ht v := by
  induction p generalizing t with
  | output z =>
    cases z <;> simp only [Within, RealProtocol.depth] at hp ⊢ <;> omega
  | query _ _ l r il ir =>
    rw [Within] at hp
    rw [RealProtocol.depth]
    have := il hp.1
    have := ir hp.2
    omega

/-- Local input substitutions leave the set of syntactic paths unchanged. -/
theorem comap_paths {ht : Fin s → ℕ} {v : Fin s}
    (p : RealProtocol X Y (Z ⊕ Fin s)) {t : ℕ} (hp : Within ht v p t)
    (f : U → X) (g : W → Y) : Within ht v (p.comap f g) t := by
  induction p generalizing t with
  | output z =>
    rw [RealProtocol.comap]
    cases z <;> exact hp
  | query _ _ _ _ il ir =>
    rw [Within] at hp
    rw [RealProtocol.comap, Within]
    exact ⟨il hp.1, ir hp.2⟩

/-- Change the players' inputs locally, keeping every local and global budget. -/
noncomputable def comap (P : ComparisonDAG R s b h) (f : U → X) (g : W → Y) :
    ComparisonDAG (fun x y => R (f x) (g y)) s b h where
  a v x := P.a v (f x)
  b v y := P.b v (g y)
  root := P.root
  row x := P.row (f x)
  col y := P.col (g y)
  ht := P.ht
  hroot := P.hroot
  tree v := (P.tree v).comap f g
  localDepth v := (RealProtocol.depth_comap f g _).le.trans (P.localDepth v)
  paths v := comap_paths _ (P.paths v) f g
  correct v x y hxy := by
    rw [RealProtocol.run_comap]
    exact P.correct v (f x) (g y) hxy

/-- Relabelling every leaf as a final answer entails no continuation cost. -/
theorem answer_paths {v : Fin s} (p : RealProtocol X Y Z) {t : ℕ}
    (hp : p.depth + t ≤ h) :
    Within (fun _ : Fin s => h) v (p.map Sum.inl) t := by
  induction p generalizing t with
  | output z =>
    rw [RealProtocol.depth] at hp
    rw [RealProtocol.map, Within]
    omega
  | query _ _ l r il ir =>
    rw [RealProtocol.depth] at hp
    rw [RealProtocol.map, Within]
    exact ⟨il (by omega), ir (by omega)⟩

/-- A real comparison tree fits at a single full vertex. -/
noncomputable def ofProtocol (p : RealProtocol X Y Z) (hp : p.depth ≤ h)
    (hs : ∀ x y, R x y (p.run x y)) : ComparisonDAG R 1 h h where
  a _ _ := 0
  b _ _ := 0
  root := 0
  row _ := rfl
  col _ := rfl
  ht _ := h
  hroot := le_rfl
  tree _ := p.map Sum.inl
  localDepth _ := (RealProtocol.depth_map _ _).le.trans hp
  paths v := answer_paths (v := v) p (t := 0) hp
  correct _ x y _ := by
    rw [RealProtocol.run_map]
    exact hs x y

variable (P : ComparisonDAG R s b h)

/-- Substitute a protocol for each jump. The continuation may depend on the
length of the path to that occurrence, even when two leaves jump to the same
vertex. We only require a weight bound for lengths that can fit in the tree. -/
private theorem splice {v : Fin s} {t m : ℕ} (Q : X → Y → U → Prop)
    (p : RealProtocol X Y (Z ⊕ Fin s)) (hp : Within P.ht v p t)
    (hm : p.depth + t ≤ m)
    (done : ∀ z, ∃ u, ∀ x y, R x y z → Q x y u)
    (jump : ∀ w, w < v → ∀ i, i ≤ p.depth + t → P.ht w + i ≤ P.ht v →
      ∃ q : RealProtocol X Y U, q.depth + i ≤ m ∧
        ∀ x y, P.b w y ≤ P.a w x → Q x y (q.run x y)) :
    ∃ q : RealProtocol X Y U, q.depth + t ≤ m ∧
      ∀ x y, Sum.elim (R x y) (fun w => P.b w y ≤ P.a w x) (p.run x y) →
        Q x y (q.run x y) := by
  induction p generalizing t with
  | output z =>
    cases z with
    | inl z =>
      obtain ⟨u, hu⟩ := done z
      exact ⟨.output u, hm, hu⟩
    | inr w =>
      rw [Within] at hp
      exact jump w hp.1 t (Nat.le_add_left _ _) hp.2
  | query a d l r il ir =>
    rw [Within] at hp
    rw [RealProtocol.depth] at hm jump
    obtain ⟨ql, hl, gl⟩ := il hp.1 (by omega)
      (fun w hw i hi => jump w hw i (by omega))
    obtain ⟨qr, hr, gr⟩ := ir hp.2 (by omega)
      (fun w hw i hi => jump w hw i (by omega))
    refine ⟨.query a d ql qr, ?_, ?_⟩
    · rw [RealProtocol.depth]
      omega
    · intro x y
      rw [RealProtocol.run, RealProtocol.run]
      split
      · exact gl x y
      · exact gr x y

include P in
/-- Unfold from the root, erasing all sharing. This only controls depth. -/
theorem unfold_tree :
    ∃ p : RealProtocol X Y Z, p.depth ≤ h ∧ ∀ x y, R x y (p.run x y) := by
  have aux (v : Fin s) : ∃ p : RealProtocol X Y Z, p.depth ≤ P.ht v ∧
      ∀ x y, P.b v y ≤ P.a v x → R x y (p.run x y) := by
    induction v using WellFoundedLT.induction with
    | _ v ih =>
      have jump (w : Fin s) (hw : w < v) (i : ℕ) (_ : i ≤ (P.tree v).depth + 0)
          (hi : P.ht w + i ≤ P.ht v) :
          ∃ q : RealProtocol X Y Z, q.depth + i ≤ P.ht v ∧
            ∀ x y, P.b w y ≤ P.a w x → R x y (q.run x y) := by
        obtain ⟨q, hq, g⟩ := ih w hw
        exact ⟨q, by omega, g⟩
      obtain ⟨p,hp,f⟩ := P.splice R (P.tree v) (P.paths v) (depth_le _ (P.paths v))
        (fun z => ⟨z, fun _ _ hz => hz⟩) jump
      exact ⟨p, hp, fun x y hxy => f x y (P.correct v x y hxy)⟩
  obtain ⟨p,hp,f⟩ := aux P.root
  exact ⟨p, hp.trans P.hroot, fun x y => f x y (by rw [P.row, P.col])⟩

private def BlockOK (v : Fin s) (k : ℕ) (x : X) (y : Y) : Z ⊕ Fin s → Prop
  | .inl z => R x y z
  | .inr w => P.b w y ≤ P.a w x ∧ w < v ∧ P.ht w + k ≤ P.ht v

private theorem expand (v : Fin s) (k : ℕ) (hk : 1 ≤ k) :
    ∃ p : RealProtocol X Y (Z ⊕ Fin s), p.depth ≤ k+b-1 ∧
      ∀ x y, P.b v y ≤ P.a v x → P.BlockOK v k x y (p.run x y) := by
  induction v using WellFoundedLT.induction generalizing k with
  | _ v ih =>
    have ht := P.localDepth v
    have jump (w : Fin s) (hw : w < v) (i : ℕ) (hi : i ≤ (P.tree v).depth + 0)
        (hvw : P.ht w + i ≤ P.ht v) :
        ∃ q : RealProtocol X Y (Z ⊕ Fin s), q.depth + i ≤ k+b-1 ∧
          ∀ x y, P.b w y ≤ P.a w x → P.BlockOK v k x y (q.run x y) := by
      by_cases hki : k ≤ i
      · refine ⟨.output (.inr w), ?_, fun _ _ hxy => ⟨hxy, hw, by omega⟩⟩
        rw [RealProtocol.depth]
        omega
      obtain ⟨q,hq,g⟩ := ih w hw (k-i) (by omega)
      refine ⟨q, by omega, ?_⟩
      intro x y hxy
      have ok := g x y hxy
      cases eq : q.run x y with
      | inl z => rw [eq] at ok; exact ok
      | inr u =>
        rw [eq, BlockOK] at ok
        obtain ⟨hu,lt,hu'⟩ := ok
        exact ⟨hu, lt.trans hw, by omega⟩
    obtain ⟨p,hp,f⟩ := P.splice (P.BlockOK v k) (P.tree v) (P.paths v)
      (show (P.tree v).depth + 0 ≤ k+b-1 by omega)
      (fun z => ⟨.inl z, fun _ _ hz => hz⟩) jump
    exact ⟨p, hp, fun x y hxy => f x y (P.correct v x y hxy)⟩

/-- Batch comparisons at each vertex. Rejection is allowed only outside its
triangle. Every answer and every jump is sound on *all* inputs returning it. -/
theorem blocks (hk : 1 ≤ k) (hb : b ≤ k) (v : Fin s) :
    ∃ p : RealProtocol X Y (Option (Z ⊕ Fin s)), p.depth ≤ 2*k ∧ ∀ x y,
      match p.run x y with
      | none => ¬ P.b v y ≤ P.a v x
      | some (.inl z) => R x y z
      | some (.inr w) => P.b w y ≤ P.a w x ∧ w < v ∧ P.ht w + k ≤ P.ht v := by
  obtain ⟨p, hp, ok⟩ := P.expand v k hk
  refine ⟨.query (P.a v) (P.b v) (.output none) (p.map some), ?_, ?_⟩
  · rw [RealProtocol.depth, RealProtocol.depth, RealProtocol.depth_map]
    omega
  · intro x y
    rw [RealProtocol.run]
    by_cases he : P.a v x < P.b v y
    · rw [ite_eq_left he]
      exact not_le.mpr he
    · have good := ok x y (le_of_not_gt he)
      rw [ite_eq_right he, RealProtocol.run_map]
      cases eq : p.run x y <;> rw [eq] at good <;> exact good

end ComparisonDAG

/-- Height certificate for the binary covers of a triangle DAG. The cover
choices are existential, as in the original size-only definition. -/
def TriangleDAG.HasDepth (T : TriangleDAG R s) (h : ℕ) : Prop :=
  ∃ ht : Fin s → ℕ, ht T.root ≤ h ∧ ∀ v,
    (∃ z, ∀ x y, T.b v y ≤ T.a v x → R x y z) ∨
    ∃ u w, u < v ∧ w < v ∧ ht u < ht v ∧ ht w < ht v ∧
      ∀ x y, T.b v y ≤ T.a v x → T.b u y ≤ T.a u x ∨ T.b w y ≤ T.a w x

/-- Every size-only DAG admits the vertex order itself as a height bound. -/
theorem TriangleDAG.hasDepth_root (T : TriangleDAG R s) : T.HasDepth T.root.val := by
  refine ⟨Fin.val, le_rfl, ?_⟩
  intro v
  rcases T.step v with answer | ⟨u,w,hu,hw,hc⟩
  · exact .inl answer
  · exact .inr ⟨u,w,hu,hw,hu,hw,hc⟩

/-- A binary triangle cover needs only one comparison at its parent.
If the first child misses the input, the second must contain it. -/
noncomputable def TriangleDAG.toComparison (T : TriangleDAG R s) (hh : T.HasDepth h) :
    ComparisonDAG R s 1 h := by
  let ht := hh.choose
  have step := hh.choose_spec.2
  have trees (v : Fin s) : ∃ p : RealProtocol X Y (Z ⊕ Fin s),
      p.depth ≤ 1 ∧ Within ht v p 0 ∧ ∀ x y, T.b v y ≤ T.a v x →
        Sum.elim (R x y) (fun w => T.b w y ≤ T.a w x) (p.run x y) := by
    rcases step v with ⟨z,hz⟩|⟨u,w,hu,hw,du,dw,cover⟩
    · exact ⟨.output (.inl z), Nat.zero_le _, Nat.zero_le _, hz⟩
    · refine ⟨.query (T.a u) (T.b u) (.output (.inr w)) (.output (.inr u)),
        le_rfl, ⟨⟨hw,dw⟩,⟨hu,du⟩⟩, ?_⟩
      intro x y hxy
      rw [RealProtocol.run]
      split
      · next hmiss => exact (cover x y hxy).resolve_left (not_le.mpr hmiss)
      · next hhit => exact le_of_not_gt hhit
  exact ⟨T.a, T.b, T.root, T.row, T.col, ht, hh.choose_spec.1,
    fun v => (trees v).choose, fun v => (trees v).choose_spec.1,
    fun v => (trees v).choose_spec.2.1, fun v => (trees v).choose_spec.2.2⟩

end TriangleLift
