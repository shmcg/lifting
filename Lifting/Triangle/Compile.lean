module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Compiling comparisons into shared rectangle DAGs

A list is in reverse topological order. Each new node may cite any two
earlier nodes, including nodes cited elsewhere. Covers need only inclusion.
-/
namespace TriangleLift
open Finset
variable {X Y Z : Type*} {R : X → Y → Z → Prop}

abbrev Box (X Y : Type*) := Set X × Set Y

def Inside (p : Box X Y) (x : X) (y : Y) : Prop := x ∈ p.1 ∧ y ∈ p.2

def Rule (R : X → Y → Z → Prop) (l : List (Box X Y)) (p : Box X Y) : Prop :=
  (∃ z, ∀ x y, Inside p x y → R x y z) ∨
  ∃ a ∈ l, ∃ b ∈ l, ∀ x y, Inside p x y → Inside a x y ∨ Inside b x y

inductive Built (R : X → Y → Z → Prop) : List (Box X Y) → Prop
  | nil : Built R []
  | cons {p l} : Built R l → Rule R l p → Built R (p :: l)

def RectDAG (R : X → Y → Z → Prop) (m : ℕ) : Prop :=
  ∃ l, Built R l ∧ l.length ≤ m ∧ (Set.univ, Set.univ) ∈ l

def Extends (R : X → Y → Z → Prop) (l l' : List (Box X Y)) (m : ℕ) : Prop :=
  Built R l' ∧ l'.length ≤ l.length + m ∧ ∀ p ∈ l, p ∈ l'

theorem Extends.trans {l l' l'' : List (Box X Y)} {m n : ℕ}
    (h : Extends R l l' m) (g : Extends R l' l'' n) : Extends R l l'' (m+n) :=
  ⟨g.1, by have := h.2.1; have := g.2.1; omega,
   fun p hp => g.2.2 p (h.2.2 p hp)⟩

theorem Extends.add {l : List (Box X Y)} {p : Box X Y}
    (h : Built R l) (g : Rule R l p) : Extends R l (p :: l) 1 :=
  ⟨.cons h g, by simp, fun _ hp => List.mem_cons_of_mem _ hp⟩

theorem Rule.mono {l l' : List (Box X Y)} {p : Box X Y}
    (h : Rule R l p) (g : ∀ q ∈ l, q ∈ l') : Rule R l' p := by
  rcases h with a|⟨a,ha,b,hb,hc⟩
  · exact .inl a
  · exact .inr ⟨a,g _ ha,b,g _ hb,hc⟩

variable [Nonempty Z]

theorem splitRows {ι : Type*} (C : Finset ι) (f : X → ι) (A : Set X) (B : Set Y)
    {l : List (Box X Y)} (hl : Built R l) (hf : ∀ x ∈ A, f x ∈ C)
    (h : ∀ i ∈ C, Rule R l ({x | x ∈ A ∧ f x = i}, B)) :
    ∃ l', Extends R l l' (2*C.card + 1) ∧ (A,B) ∈ l' := by
  classical
  induction C using Finset.induction_on generalizing A with
  | empty =>
    have hr : Rule R l (A,B) :=
      .inl ⟨Classical.arbitrary Z, fun x _ hx => (notMem_empty _ (hf x hx.1)).elim⟩
    exact ⟨_, by simpa using Extends.add hl hr,List.mem_cons_self⟩
  | @insert i C hi ih =>
    let D := {x | x ∈ A ∧ f x ≠ i}
    obtain ⟨l',h',hD⟩ := ih D (fun x hx => (mem_insert.mp (hf x hx.1)).resolve_left hx.2)
      (fun j hj => by
        have ne : j ≠ i := by rintro rfl; contradiction
        have e : {x | x ∈ D ∧ f x = j} = {x | x ∈ A ∧ f x = j} := by
          ext x
          simp only [D, Set.mem_ofPred_eq]
          exact ⟨fun a => ⟨a.1.1,a.2⟩, fun a => ⟨⟨a.1, a.2 ▸ ne⟩,a.2⟩⟩
        rw [e]
        exact h j (mem_insert_of_mem hj))
    let P : Box X Y := ({x | x ∈ A ∧ f x = i},B)
    have hp : Rule R l' P := (h i (mem_insert_self _ _)).mono h'.2.2
    have hr : Rule R (P::l') (A,B) := by
      refine .inr ⟨P,List.mem_cons_self,(D,B),List.mem_cons_of_mem _ hD,?_⟩
      intro x y hx
      by_cases e : f x = i
      · exact .inl ⟨⟨hx.1,e⟩,hx.2⟩
      · exact .inr ⟨⟨hx.1,e⟩,hx.2⟩
    refine ⟨(A,B)::P::l',?_,List.mem_cons_self⟩
    rw [card_insert_of_notMem hi, show 2*(C.card+1)+1 = 2*C.card+1+1+1 by omega]
    exact (h'.trans (Extends.add h'.1 hp)).trans (Extends.add (.cons h'.1 hp) hr)

omit [Nonempty Z] in
theorem batch {ι : Type*} (C : Finset ι) (F : ι → Box X Y) (m : ℕ)
    {l : List (Box X Y)} (hl : Built R l)
    (step : ∀ i ∈ C, ∀ l', Built R l' → (∀ p ∈ l, p ∈ l') →
      ∃ l'', Extends R l' l'' m ∧ F i ∈ l'') :
    ∃ l', Extends R l l' (C.card*m) ∧ ∀ i ∈ C, F i ∈ l' := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨l, ⟨hl,by simp,fun _ hp => hp⟩, by simp⟩
  | @insert i C hi ih =>
    obtain ⟨l',g,q⟩ := ih (fun j hj => step j (mem_insert_of_mem hj))
    obtain ⟨l'',g',hp⟩ := step i (mem_insert_self _ _) l' g.1 g.2.2
    rw [card_insert_of_notMem hi,add_mul,one_mul]
    refine ⟨l'',g.trans g',?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact hp
    · exact g'.2.2 _ (q j h)

variable {s : ℕ} {ι : Type*} [Fintype ι]

/-- Bob's threshold may depend on a seed chosen by Alice. -/
theorem compile (seed : X → ι) (A : Fin s → X → ℝ) (B : Fin s → ι → Y → ℝ)
    (L : Fin s → Finset ℝ) (k : ℕ) (hc : ∀ v, (L v).card ≤ k)
    (hA : ∀ v x, A v x ∈ L v) (r : Fin s) (ha : ∀ x, A r x = 0)
    (hb : ∀ i y, B r i y = 0)
    (step : ∀ v, (∀ t ∈ L v, ∃ z, ∀ x y, t ≤ A v x → B v (seed x) y ≤ t → R x y z) ∨
       ∃ u w, u < v ∧ w < v ∧ ∀ x y, B v (seed x) y ≤ A v x →
         B u (seed x) y ≤ A u x ∨ B w (seed x) y ≤ A w x) :
    let K := Fintype.card ι * k
    RectDAG R (s * (K * (2*K+1)) + (2*K+1)) := by
  classical
  intro K
  let C (v : Fin s) := (univ : Finset ι) ×ˢ L v
  have ccard (v) : (C v).card ≤ K := by
    unfold C
    rw [card_product, card_univ]
    exact Nat.mul_le_mul_left _ (hc v)
  let f (v : Fin s) (x : X) := (seed x, A v x)
  have hf (v x) : f v x ∈ C v := mem_product.mpr ⟨mem_univ _,hA v x⟩
  let D (v : Fin s) (t : ι × ℝ) : Box X Y :=
    ({x | seed x = t.1 ∧ t.2 ≤ A v x}, {y | B v t.1 y ≤ t.2})
  have build (n : ℕ) : ∃ l, Built R l ∧ l.length ≤ n * (K * (2*K+1)) ∧
      ∀ v : Fin s, v.val < n → ∀ t ∈ C v, D v t ∈ l := by
    induction n with
    | zero => exact ⟨[],.nil,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨l,hl,hsize,done⟩ := ih
      by_cases hn : n < s
      · let v : Fin s := ⟨n,hn⟩
        have one : ∀ t ∈ C v, ∀ l', Built R l' → (∀ p ∈ l, p ∈ l') →
            ∃ l'', Extends R l' l'' (2*K+1) ∧ D v t ∈ l'' := by
          intro t ht' l' hl' keep
          have parent (x y) (h : Inside (D v t) x y) : B v (seed x) y ≤ A v x := by
            rw [show seed x = t.1 from h.1.1]
            exact le_trans h.2 h.1.2
          rcases step v with leaf|⟨u,w,hu,hw,hcover⟩
          · obtain ⟨z,hz⟩ := leaf t.2 (mem_product.mp ht').2
            have rule : Rule R l' (D v t) := by
              refine .inl ⟨z,?_⟩
              intro x y h
              apply hz x y h.1.2
              rw [show seed x = t.1 from h.1.1]
              exact h.2
            exact ⟨D v t :: l',⟨.cons hl' rule,by simp,fun _ h => List.mem_cons_of_mem _ h⟩,
              List.mem_cons_self⟩
          -- On each row class the first comparison has a fixed threshold.
          -- For columns failing it, one minimum row covers the entire class.
          have cells (i) (hi : i ∈ C u) :
              Rule R l' ({x | x ∈ (D v t).1 ∧ f u x = i}, (D v t).2) := by
            let P := {x | x ∈ (D v t).1 ∧ f u x = i}
            let T := (L w).filter fun a => ∃ x ∈ P, A w x = a
            by_cases hP : P.Nonempty
            · obtain ⟨x₀,h₀⟩ := hP
              have ht : T.Nonempty := ⟨A w x₀,mem_filter.mpr ⟨hA w x₀,x₀,h₀,rfl⟩⟩
              obtain ⟨x',hx',he⟩ := (mem_filter.mp (T.min'_mem ht)).2
              refine .inr ⟨_,keep _ (done u hu i hi),_,keep _ (done w hw _ (hf w x')),?_⟩
              intro x y h
              have hx : x ∈ P := h.1
              by_cases hy : B u (seed x') y ≤ A u x'
              · left
                rw [← show f u x = i from hx.2]
                have eq : seed x' = seed x := hx'.1.1.trans hx.1.1.symm
                have eq' : A u x' = A u x := congrArg Prod.snd (hx'.2.trans hx.2.symm)
                rw [eq,eq'] at hy
                exact ⟨⟨rfl,le_rfl⟩,hy⟩
              · right
                have hwy := (hcover x' y (parent x' y ⟨hx'.1,h.2⟩)).resolve_left hy
                refine ⟨⟨hx.1.1.trans hx'.1.1.symm,?_⟩,hwy⟩
                change A w x' ≤ A w x
                rw [he]
                exact T.min'_le _ (mem_filter.mpr ⟨hA w x,x,hx,rfl⟩)
            · exact .inl ⟨Classical.arbitrary Z,fun x _ h => (hP ⟨x,h.1⟩).elim⟩
          obtain ⟨o,ho,hD⟩ := splitRows (C u) (f u) _ _ hl' (fun x _ => hf u x) cells
          exact ⟨o,⟨ho.1,by have := ho.2.1; have := ccard u; omega,ho.2.2⟩,hD⟩
        obtain ⟨o,ho,q⟩ := batch (C v) (D v) _ hl one
        refine ⟨o,ho.1,?_,?_⟩
        · rw [Nat.succ_mul]
          exact ho.2.1.trans (Nat.add_le_add hsize (Nat.mul_le_mul_right _ (ccard v)))
        · intro j hj t ht
          by_cases h : j.val < n
          · exact ho.2.2 _ (done j h t ht)
          · have e : j = v := Fin.ext (by change j.val = n; omega)
            subst j
            exact q t ht
      · exact ⟨l,hl,hsize.trans (Nat.mul_le_mul_right _ (Nat.le_succ n)),
          fun j _ => done j (by omega)⟩
  obtain ⟨l,hl,hs,h⟩ := build s
  have top (t) (ht : t ∈ C r) : Rule R l ({x | x ∈ Set.univ ∧ f r x = t},Set.univ) := by
    have hd := h r r.isLt t ht
    refine .inr ⟨_,hd,_,hd,?_⟩
    intro x y hx
    left
    rw [← show f r x = t from hx.1.2]
    exact ⟨⟨rfl,le_rfl⟩,by change B r (seed x) y ≤ A r x; rw [hb,ha]⟩
  obtain ⟨o,ho,hroot⟩ := splitRows (C r) (f r) _ _ hl (fun x _ => hf r x) top
  exact ⟨o,ho.1,by have := ho.2.1; have := ccard r; omega,hroot⟩

/-- Pull every rectangle back along the players' input maps. A sink may
receive a new answer depending on its entire original rectangle and its
answer there. The new answer must work throughout the preimage. -/
theorem RectDAG.pull {X Y Z U W T : Type*} {R : X → Y → Z → Prop}
    {Q : U → W → T → Prop} {m : ℕ} (h : RectDAG R m) (f : U → X) (g : W → Y)
    (sink : ∀ (p : Box X Y) (z : Z), (∀ x y, Inside p x y → R x y z) →
      ∃ t, ∀ u w, Inside p (f u) (g w) → Q u w t) :
    RectDAG Q m := by
  let pull (p : Box X Y) : Box U W := (f ⁻¹' p.1, g ⁻¹' p.2)
  obtain ⟨l, hl, size, root⟩ := h
  refine ⟨l.map pull, ?_, by simpa using size, List.mem_map.mpr ⟨_, root, rfl⟩⟩
  clear size root
  induction hl with
  | nil => exact .nil
  | @cons p l _ rule ih =>
    refine .cons ih ?_
    rcases rule with ⟨z,hz⟩ | ⟨a,ha,b,hb,hcover⟩
    · exact .inl (sink p z hz)
    · exact .inr ⟨pull a, List.mem_map.mpr ⟨_, ha, rfl⟩, pull b, List.mem_map.mpr ⟨_, hb, rfl⟩,
        fun u w hu => hcover (f u) (g w) hu⟩

end TriangleLift
