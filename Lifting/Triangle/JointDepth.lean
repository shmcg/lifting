module

public import Lifting.Triangle.Compile

@[expose] public section

/-!
# Rectangle DAGs with a depth certificate

Vertices are rectangles with a natural number recording an upper bound
on remaining depth. Strict decrease along both edges prevents cycles.
To recover the original list-based model, sort the vertices by height.
-/

namespace TriangleLift

open Finset
variable {X Y Z : Type} {R : X → Y → Z → Prop} {m d : ℕ}

/-- A rectangle together with the height available at this vertex. -/
abbrev RankedBox (X Y : Type) := Box X Y × ℕ

/-- A binary cover by two strictly lower vertices in the same DAG. -/
def LowerCover (S : Finset (RankedBox X Y)) (v : RankedBox X Y) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a.2 < v.2 ∧ b.2 < v.2 ∧
    ∀ x y, Inside v.1 x y → Inside a.1 x y ∨ Inside b.1 x y

/-- Each vertex is a sound sink or has a pair of children. -/
def JointRule (R : X → Y → Z → Prop) (S : Finset (RankedBox X Y))
    (v : RankedBox X Y) : Prop :=
  (∃ z, ∀ x y, Inside v.1 x y → R x y z) ∨ LowerCover S v

/-- One rectangle DAG of size at most `m` and depth at most `d` from
the full root. In particular, visits to a shared vertex have access to
the same pair of children. -/
def JointRect (R : X → Y → Z → Prop) (m d : ℕ) : Prop :=
  ∃ S : Finset (RankedBox X Y), S.card ≤ m ∧
    (∃ h ≤ d, ((Set.univ, Set.univ), h) ∈ S) ∧ ∀ v ∈ S, JointRule R S v

theorem JointRect.mono {m' d' : ℕ} (h : JointRect R m d) (hm : m ≤ m') (hd : d ≤ d') :
    JointRect R m' d' := by
  obtain ⟨S, hs, ⟨a, ha, ha'⟩, hstep⟩ := h
  exact ⟨S, hs.trans hm, ⟨a, ha.trans hd, ha'⟩, hstep⟩

private theorem orderByHeight (S : Finset (RankedBox X Y))
    (hstep : ∀ v ∈ S, JointRule R S v) :
    ∃ l, Built R l ∧ l.length ≤ S.card ∧ ∀ v ∈ S, v.1 ∈ l := by
  classical
  induction S using Finset.induction_on_max_value (fun x : RankedBox X Y => x.2) with
  | empty => exact ⟨[], .nil, by simp, by simp⟩
  | insert a S ha hm ih =>
    have prior (v) (hv : v ∈ insert a S) : JointRule R S v := by
      have hm' : v.2 ≤ a.2 := by
        rcases mem_insert.mp hv with rfl | h
        · exact le_rfl
        · exact hm v h
      have keep (w) (hw : w ∈ insert a S) (lt : w.2 < v.2) : w ∈ S :=
        (mem_insert.mp hw).resolve_left fun e => (lt.trans_le hm').ne (congrArg Prod.snd e)
      rcases hstep v hv with sink | ⟨b, hb, c, hc, lb, lc, cover⟩
      · exact .inl sink
      · exact .inr ⟨b, keep b hb lb, c, keep c hc lc, lb, lc, cover⟩
    obtain ⟨l, hl, size, keep⟩ := ih fun v hv => prior v (mem_insert_of_mem hv)
    have rule : Rule R l a.1 := by
      rcases prior a (mem_insert_self _ _) with sink | ⟨b, hb, c, hc, _, _, cover⟩
      · exact .inl sink
      · exact .inr ⟨_, keep b hb, _, keep c hc, cover⟩
    refine ⟨_, .cons hl rule, ?_, ?_⟩
    · rw [List.length_cons, card_insert_of_notMem ha]
      exact Nat.succ_le_succ size
    · intro v hv
      rcases mem_insert.mp hv with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (keep v h)

/-- Forgetting heights gives the original notion of a rectangle DAG. -/
theorem JointRect.forget (h : JointRect R m d) : RectDAG R m := by
  obtain ⟨S, hs, ⟨_, _, hr⟩, step⟩ := h
  obtain ⟨l, hl, size, keep⟩ := orderByHeight S step
  exact ⟨l, hl, size.trans hs, keep _ hr⟩

/-- Private preprocessing and sound relabelling preserve both resources. -/
theorem JointRect.pull {U W T : Type} {Q : U → W → T → Prop}
    (h : JointRect R m d) (f : U → X) (g : W → Y)
    (sink : ∀ (p : Box X Y) (z : Z), (∀ x y, Inside p x y → R x y z) →
      ∃ t, ∀ u w, Inside p (f u) (g w) → Q u w t) :
    JointRect Q m d := by
  classical
  let pull (v : RankedBox X Y) : RankedBox U W := ((f ⁻¹' v.1.1, g ⁻¹' v.1.2), v.2)
  obtain ⟨S, hs, ⟨a, ha, hr⟩, step⟩ := h
  refine ⟨S.image pull, card_image_le.trans hs,
    ⟨a, ha, mem_image.mpr ⟨_, hr, rfl⟩⟩, ?_⟩
  intro v hv
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
  rcases step p hp with ⟨z, hz⟩ | ⟨b, hb, c, hc, lb, lc, cover⟩
  · exact .inl (sink p.1 z hz)
  · exact .inr ⟨pull b, mem_image_of_mem _ hb, pull c, mem_image_of_mem _ hc, lb, lc,
      fun u w hu => cover (f u) (g w) hu⟩

end TriangleLift
