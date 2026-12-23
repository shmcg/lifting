import PCProof.PolySyntax

/-!
# Combining projected cubes in a rectangle DAG

This is the deterministic assembly in §§8–9 of *Constant-size lifting for
polynomial calculus degree*. Both sides can now own logical variables.
Each side supplies a list of projected terms at every node and a span
certificate for every requested cover. We combine matched certificates
without expanding the DAG to a tree. The output retains the subcube lines,
which translate to ordinary polynomial calculus over an arbitrary field.
-/

namespace PCAll
open PCL Finset
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [DecidableEq I] [Fintype I]
variable {K : Type} [Field K] {D s : ℕ} {R : (I → Bool) → Z → Prop}

abbrev Term (I : Type) := Finset I × (I → Bool)

def Fits (p : Term I) (z : I → Bool) : Prop :=
  ∀ i ∈ p.1, z i = p.2 i

def ind (K : Type) [Field K] (p : Term I) : (I → Bool) → K :=
  cube K p.1 p.2

/-- A projection can use arbitrary fresh literals in the degree budget.
The monomial multipliers in the simultaneous cover lemma correspond to
the special case in which all the new literals are positive. -/
def Refines (a b : Term I) : Prop := b.1 ⊆ a.1 ∧ Fits b a.2

def spanTerms (K : Type) [Field K] (D : ℕ) (L : Set (Term I)) :
    Submodule K ((I → Bool) → K) :=
  Submodule.span K {f | ∃ p ∈ L, ∃ a : Term I, Refines a p ∧ a.1.card ≤ D ∧ f = ind K a}

/-- Intermediate sums of indicators of previously derived cubes. Only
cube lines enter the derivation. -/
def derived (K : Type) [Field K] (R : (I → Bool) → Z → Prop) (D : ℕ) :
    Submodule K ((I → Bool) → K) :=
  Submodule.span K {f | ∃ p : Term I, PC K R D p.1 p.2 ∧ f = ind K p}

private lemma lineSize {S : Finset I} {v : I → Bool} (h : PC K R D S v) :
    S.card ≤ D := by
  cases h with
  | start size _ => exact size
  | step size _ _ _ _ _ _ _ => exact size

/-- A cube in the span of the known indicators can itself be added
as a line, using the identity map on the known cubes. -/
theorem cube_of_mem {S : Finset I} {x : I → Bool}
    (hs : S.card ≤ D) (h : cube K S x ∈ derived K R D) :
    PC K R D S x := by
  refine .step hs {p : Term I | PC K R D p.1 p.2} id
    (fun _ hp => lineSize hp) (fun _ _ => Subset.refl _)
    (fun _ _ _ _ => rfl) (fun _ hp => hp) ?_
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨p,hp,rfl⟩
  exact Submodule.subset_span ⟨p,hp,rfl⟩

theorem derived_of_line {S : Finset I} {v : I → Bool} (h : PC K R D S v) :
    cube K S v ∈ derived K R D :=
  Submodule.subset_span ⟨(S,v), h, rfl⟩

/-- A single refinement can be added by a one-summand inference. -/
theorem refine_mem {S T : Finset I} {x : I → Bool}
    (hp : PC K R D S x) (hst : S ⊆ T) (ht : T.card ≤ D) :
    cube K T x ∈ derived K R D := by
  apply derived_of_line
  refine .step ht {(T,x)} (fun _ => (S,x)) ?_ ?_ ?_ (fun _ _ => hp) ?_
  · rintro _ rfl
    exact ht
  · rintro _ rfl
    exact hst
  · rintro _ rfl _ _
    rfl
  · exact Submodule.subset_span ⟨(T,x),rfl,rfl⟩

omit [Fintype I] in
private lemma intersection (p q : Term I) (z : I → Bool) (hp : Fits p z) (hq : Fits q z) :
    ind K p * ind K q = cube K (p.1 ∪ q.1) z := by
  classical
  funext y
  have h : (∀ i ∈ p.1 ∪ q.1, y i = z i) ↔
      (∀ i ∈ p.1, y i = p.2 i) ∧ (∀ i ∈ q.1, y i = q.2 i) := by
    simp only [forall_mem_union]
    exact ⟨fun H => ⟨fun i hi => (H.1 i hi).trans (hp i hi),
      fun i hi => (H.2 i hi).trans (hq i hi)⟩,
      fun H => ⟨fun i hi => (H.1 i hi).trans (hp i hi).symm,
      fun i hi => (H.2 i hi).trans (hq i hi).symm⟩⟩
  simp only [Pi.mul_apply, ind, cube, h]
  split_ifs <;> simp_all

omit [Fintype I] [DecidableEq I] in
private lemma emptyIntersection (p q : Term I) (h : ¬∃ z, Fits p z ∧ Fits q z) :
    ind K p * ind K q = 0 := by
  funext y
  simp only [Pi.mul_apply, ind, cube, Pi.zero_apply]
  split_ifs with h₁ h₂
  · exact (h ⟨y,h₁,h₂⟩).elim
  all_goals simp

private lemma refinePair {p q a b : Term I} (ha : Refines a p) (hb : Refines b q)
    (sa : a.1.card ≤ D) (sb : b.1.card ≤ D)
    (hp : ind K p * ind K q ∈ derived K R (2 * D)) :
    ind K a * ind K b ∈ derived K R (2 * D) := by
  by_cases hz : ∃ z, Fits a z ∧ Fits b z
  · obtain ⟨z, za, zb⟩ := hz
    have zp : Fits p z := fun i hi => (za i (ha.1 hi)).trans (ha.2 i hi)
    have zq : Fits q z := fun i hi => (zb i (hb.1 hi)).trans (hb.2 i hi)
    rw [intersection p q z zp zq] at hp
    rw [intersection a b z za zb]
    have hs := union_subset_union ha.1 hb.1
    have ht : (a.1 ∪ b.1).card ≤ 2 * D := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add sa sb)
    exact refine_mem (cube_of_mem ((card_le_card hs).trans ht) hp) hs ht
  · rw [emptyIntersection a b hz]
    exact Submodule.zero_mem _

/-- The validity test for a sink only uses realization of the listed
projections, without requiring pointwise containment of a physical cube. -/
private lemma sinkPair {p q : Term I}
    (sa : p.1.card ≤ D) (sb : q.1.card ≤ D) (a : Z)
    (valid : ∀ z, Fits p z → Fits q z → R z a) :
    ind K p * ind K q ∈ derived K R (2 * D) := by
  by_cases hz : ∃ z, Fits p z ∧ Fits q z
  · obtain ⟨z, zp, zq⟩ := hz
    rw [intersection p q z zp zq]
    apply derived_of_line
    refine .start ?_ ⟨a, ?_⟩
    · rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add sa sb)
    · intro y hy
      exact valid y (fun i hi => (hy i (mem_union_left _ hi)).trans (zp i hi))
        (fun i hi => (hy i (mem_union_right _ hi)).trans (zq i hi))
  · rw [emptyIntersection p q hz]
    exact Submodule.zero_mem _

private lemma mulSpan {L : Set (Term I)} {f g : (I → Bool) → K}
    (hf : f ∈ spanTerms K D L)
    (h : ∀ p ∈ L, ∀ a : Term I, Refines a p → a.1.card ≤ D →
      ind K a * g ∈ derived K R (2 * D)) :
    f * g ∈ derived K R (2 * D) := by
  refine Submodule.span_induction
    (p := fun u _ => u * g ∈ derived K R (2 * D)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨p,hp,a,ha,sa,rfl⟩
    exact h p hp a ha sa
  · simp
  · intro u v _ _ hu hv
    rw [add_mul]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c hu

/-- The expansion of the opposite factor can depend on which child
supplied the first term. This ensures that we only use products at the
same child, never a pair drawn from different vertices. -/
theorem matched {L : Set (Term I)} {f g : (I → Bool) → K}
    (hf : f ∈ spanTerms K D L)
    (other : ∀ p ∈ L, ∃ M : Set (Term I), g ∈ spanTerms K D M ∧
      ∀ q ∈ M, ind K p * ind K q ∈ derived K R (2 * D)) :
    f * g ∈ derived K R (2 * D) := by
  apply mulSpan hf
  intro p hp a ha sa
  obtain ⟨M, hg, pair⟩ := other p hp
  rw [mul_comm (ind K _)]
  apply mulSpan hg
  intro q hq b hb sb
  rw [mul_comm (ind K _)]
  exact refinePair ha hb sa sb (pair q hq)

omit [Fintype I] [DecidableEq I] in
/-- A two-rectangle cover of a nonempty product either has a single
containing child or splits only one side. -/
theorem splitCover {A A₁ A₂ : Set X} {B B₁ B₂ : Set Y}
    (nA : A.Nonempty) (nB : B.Nonempty)
    (h : ∀ x ∈ A, ∀ y ∈ B, (x ∈ A₁ ∧ y ∈ B₁) ∨ (x ∈ A₂ ∧ y ∈ B₂)) :
    (A ⊆ A₁ ∧ B ⊆ B₁) ∨ (A ⊆ A₂ ∧ B ⊆ B₂) ∨
    (A ⊆ A₁ ∪ A₂ ∧ B ⊆ B₁ ∧ B ⊆ B₂) ∨
    (B ⊆ B₁ ∪ B₂ ∧ A ⊆ A₁ ∧ A ⊆ A₂) := by
  obtain ⟨x, hx⟩ := nA
  obtain ⟨y, hy⟩ := nB
  by_cases a₁ : A ⊆ A₁
  · by_cases a₂ : A ⊆ A₂
    · exact .inr (.inr (.inr ⟨fun z hz => (h x hx z hz).imp And.right And.right,a₁,a₂⟩))
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp a₂
    exact .inl ⟨a₁,fun w hw => ((h z hz w hw).resolve_right fun t => hz' t.1).2⟩
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp a₁
  have b₂ : B ⊆ B₂ := fun w hw => ((h z hz w hw).resolve_left fun t => hz' t.1).2
  by_cases a₂ : A ⊆ A₂
  · exact .inr (.inl ⟨a₂,b₂⟩)
  obtain ⟨w,hw,hw'⟩ := Set.not_subset.mp a₂
  exact .inr (.inr (.inl ⟨fun r hr => (h r hr y hy).imp And.left And.left,
    fun t ht => ((h w hw t ht).resolve_right fun u => hw' u.1).2,b₂⟩))

/-- Requests on one side for the three nonempty subfamilies of a
specified pair of children. Inclusions are on the original sets. -/
structure Requests (K : Type) [Field K] (D : ℕ)
    (A A₁ A₂ : Set X) (L L₁ L₂ : Set (Term I)) : Prop where
  first : A ⊆ A₁ → ∀ p ∈ L, ind K p ∈ spanTerms K D L₁
  second : A ⊆ A₂ → ∀ p ∈ L, ind K p ∈ spanTerms K D L₂
  both : A ⊆ A₁ ∪ A₂ → ∀ p ∈ L, ind K p ∈ spanTerms K D (L₁ ∪ L₂)

/-- Invariant at each vertex. -/
def Products (K : Type) [Field K] (R : (I → Bool) → Z → Prop) (D : ℕ)
    (L M : Set (Term I)) : Prop :=
  ∀ p ∈ L, ∀ q ∈ M, ind K p * ind K q ∈ derived K R (2 * D)

/-- Simulate one internal node in degree `2 * D`. -/
theorem combine {A A₁ A₂ : Set X} {B B₁ B₂ : Set Y}
    {L L₁ L₂ M M₁ M₂ : Set (Term I)}
    (nA : L.Nonempty → A.Nonempty) (nB : M.Nonempty → B.Nonempty)
    (cover : ∀ x ∈ A, ∀ y ∈ B, (x ∈ A₁ ∧ y ∈ B₁) ∨ (x ∈ A₂ ∧ y ∈ B₂))
    (left : Requests K D A A₁ A₂ L L₁ L₂)
    (right : Requests K D B B₁ B₂ M M₁ M₂)
    (one : Products K R D L₁ M₁) (two : Products K R D L₂ M₂) :
    Products K R D L M := by
  intro p hp q hq
  rcases splitCover (nA ⟨p,hp⟩) (nB ⟨q,hq⟩) cover with
    ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨b,a,c⟩
  · exact matched (left.first a p hp) (fun u hu => ⟨M₁,right.first b q hq,one u hu⟩)
  · exact matched (left.second a p hp) (fun u hu => ⟨M₂,right.second b q hq,two u hu⟩)
  · apply matched (left.both a p hp)
    rintro u (hu | hu)
    · exact ⟨M₁,right.first b q hq,one u hu⟩
    · exact ⟨M₂,right.second c q hq,two u hu⟩
  · rw [mul_comm (ind K _)]
    apply matched (right.both b q hq)
    rintro u (hu | hu)
    · exact ⟨L₁,left.first a p hp,fun v hv => by rw [mul_comm (ind K _)]; exact one v hv u hu⟩
    · exact ⟨L₂,left.second c p hp,fun v hv => by rw [mul_comm (ind K _)]; exact two v hv u hu⟩

/-- Freeze one pair per internal vertex *before* requesting the local
identities. We use a self-loop as a marker for a sink. -/
structure Edges {T : X → Y → Z → Prop} (P : RectDAG X Y Z T s) where
  first : Fin s → Fin s
  second : Fin s → Fin s
  step : ∀ v, (first v = v ∧ ∃ a, ∀ x ∈ P.A v, ∀ y ∈ P.B v, T x y a) ∨
    (first v < v ∧ second v < v ∧ ∀ x ∈ P.A v, ∀ y ∈ P.B v,
      (x ∈ P.A (first v) ∧ y ∈ P.B (first v)) ∨
      (x ∈ P.A (second v) ∧ y ∈ P.B (second v)))

theorem edgesExist {T : X → Y → Z → Prop} (P : RectDAG X Y Z T s) :
    Nonempty (Edges P) := by
  have pick : ∀ v, ∃ u w, (u = v ∧ ∃ a, ∀ x ∈ P.A v, ∀ y ∈ P.B v, T x y a) ∨
      (u < v ∧ w < v ∧ ∀ x ∈ P.A v, ∀ y ∈ P.B v,
        (x ∈ P.A u ∧ y ∈ P.B u) ∨ (x ∈ P.A w ∧ y ∈ P.B w)) := by
    intro v
    rcases P.step v with h | ⟨u,w,h⟩
    · exact ⟨v,v,.inl ⟨rfl,h⟩⟩
    · exact ⟨u,w,.inr h⟩
  choose a b h using pick
  exact ⟨⟨a,b,h⟩⟩

/-- Outcomes of the projection and the successfully requested identities
for one player. The `realize` field permits a different completion for
each logical input and each term at a vertex. -/
structure Side (K : Type) [Field K] (D : ℕ)
    (A : Fin s → Set X) (root : Fin s) (u w : Fin s → Fin s)
    (owns : I → Prop) (read : X → I → Bool) where
  terms : Fin s → Set (Term I)
  small : ∀ v, ∀ p ∈ terms v, p.1.card ≤ D
  realize : ∀ v, ∀ p ∈ terms v, ∀ z, Fits p z → ∃ x ∈ A v, ∀ i, owns i → read x i = z i
  requests : ∀ v, u v < v →
    Requests K D (A v) (A (u v)) (A (w v)) (terms v) (terms (u v)) (terms (w v))
  full : (1 : (I → Bool) → K) ∈ spanTerms K D (terms root)

omit [Fintype I] [DecidableEq I] in
theorem Side.nonempty {A : Fin s → Set X} {root : Fin s} {u w : Fin s → Fin s}
    {owns : I → Prop} {read : X → I → Bool}
    (L : Side K D A root u w owns read) (v : Fin s) :
    (L.terms v).Nonempty → (A v).Nonempty := by
  rintro ⟨p,hp⟩
  obtain ⟨x,hx,_⟩ := L.realize v p hp p.2 (fun _ _ => rfl)
  exact ⟨x,hx⟩

/-- A bit of `true` means that Alice supplies the selected cell. -/
def merge (owner a b : I → Bool) : I → Bool := fun i => if owner i then a i else b i

/-- Given a common successful choice for the two sides, the simulated
refutation has degree at most twice the one-side budget, independently
of the number of terms, the depth, and the number of logical bits. -/
theorem assemble {owner : I → Bool} {readA : X → I → Bool} {readB : Y → I → Bool}
    (P : RectDAG X Y Z (fun x y => R (merge owner (readA x) (readB y))) s)
    (E : Edges P)
    (L : Side K D P.A P.root E.first E.second (fun i => owner i = true) readA)
    (M : Side K D P.B P.root E.first E.second (fun i => owner i = false) readB) :
    Refutes K R (2 * D) := by
  have ok : ∀ v, Products K R D (L.terms v) (M.terms v) := by
    intro v
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      rcases E.step v with ⟨_,a,h⟩ | ⟨hu,hw,cover⟩
      · intro p hp q hq
        apply sinkPair (L.small v p hp) (M.small v q hq) a
        intro z zp zq
        obtain ⟨x,hx,rx⟩ := L.realize v p hp z zp
        obtain ⟨y,hy,ry⟩ := M.realize v q hq z zq
        have eq : merge owner (readA x) (readB y) = z := by
          funext i
          cases e : owner i with
          | true => simp [merge, e, rx i e]
          | false => simp [merge, e, ry i e]
        rw [← eq]
        exact h x hx y hy
      · exact combine (L.nonempty v) (M.nonempty v) cover
          (L.requests v hu) (M.requests v hu) (ih _ hu) (ih _ hw)
  have root : (1 : (I → Bool) → K) * 1 ∈ derived K R (2 * D) :=
    matched L.full (fun p hp => ⟨M.terms P.root, M.full, ok P.root p hp⟩)
  rw [one_mul] at root
  have empty : cube K (∅ : Finset I) (fun _ => false) = 1 := by
    funext z
    simp [cube]
  rw [← empty] at root
  exact cube_of_mem (by simp) root

end
end PCAll
