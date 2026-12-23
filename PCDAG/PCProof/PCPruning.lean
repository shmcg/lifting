import PCProof.PCSections
import PCProof.PCProjection

/-!
# One deletion pass for the entire DAG

A vertex loses representatives deleted at any earlier vertex, even one on
an unrelated path. Thus a single surviving table at the parent can be used
at whichever child contains it. Right-hand exceptions are charged only for
the children actually requested. The lists depend on the first mask only.
-/
namespace PCAll.Pruning
open Finset
open scoped Classical
noncomputable section

variable {I Q : Type} {s r : ℕ}

structure Cuts (I Q : Type) (r : ℕ) where
  left : Set (Table I Q) → Finset (Table I Q)
  right : Set (Table I Q) → Finset (Finset (I × Q) × Table I Q)
  cover : ∀ B x P y, x ∈ B → (∀ i ∈ P, x i = y i) →
    x ∉ left B → (P,y) ∉ right B → Cert B P y r

variable (B : Fin s → Set (Table I Q)) (C : Cuts I Q r)

/-- Live tables at time n, independently of the mask. -/
def live : ℕ → Set (Table I Q)
  | 0 => Set.univ
  | n+1 => if h : n < s then
      {x | x ∈ live n ∧ x ∉ C.left (B ⟨n,h⟩ ∩ live n)}
    else live n

def sectionAt (v : Fin s) := B v ∩ live B C v.val

theorem survives (x : Table I Q) (n : ℕ) :
    x ∈ live B C n ↔ ∀ v : Fin s, v.val < n → x ∉ C.left (sectionAt B C v) := by
  induction n with
  | zero => simp [live]
  | succ n ih =>
    rw [live]
    split
    · rename_i h
      change (x ∈ live B C n ∧ x ∉ C.left (sectionAt B C ⟨n,h⟩)) ↔ _
      rw [ih]
      refine ⟨fun a v hv => ?_,fun a => ⟨fun v hv => a v (by omega),a _ (by simp)⟩⟩
      by_cases e : v.val < n
      · exact a.1 v e
      · have he : v = ⟨n,h⟩ := Fin.ext (by simp; omega)
        exact he.symm ▸ a.2
    · rw [ih]
      exact ⟨fun a v _ => a v (by omega),fun a v hv => a v (by omega)⟩

def lists (P : Finset (I × Q)) : Lists B r where
  mask := P
  physical := fun v => {p | p.1.card ≤ r ∧ Contained P (sectionAt B C v) p}
  narrow := fun _ _ hp => hp.1
  sound := by
    intro v p hp
    refine ⟨hp.2.1,fun x hx => ?_⟩
    obtain ⟨y,hy,he⟩ := hp.2.2 x hx
    exact ⟨y,hy.1,he⟩

def Covered (P : Finset (I × Q)) (v : Fin s) (y : Table I Q) : Prop :=
  ∃ p ∈ (lists B C P).physical v, Fits p y

theorem covered_iff (P : Finset (I × Q)) (v : Fin s) (y : Table I Q) :
    Covered B C P v y ↔ Cert (sectionAt B C v) P y r := by
  constructor
  · rintro ⟨p,hp,hy⟩
    exact ⟨p.1,hp.2.1,hp.1,fun w hw => hp.2.2 w (fun i hi => (hw i hi).trans (hy i hi))⟩
  · rintro ⟨T,hT,hc,hp⟩
    exact ⟨(T,y),⟨hc,hT,hp⟩,fun _ _ => rfl⟩

theorem child_hole {P : Finset (I × Q)} {y : Table I Q} {v : Fin s} (T : Finset (Fin s))
    (earlier : ∀ u ∈ T, u < v) (cover : ∀ x ∈ B v, ∃ u ∈ T, x ∈ B u)
    (parent : Covered B C P v y) (miss : ∀ u ∈ T, ¬ Covered B C P u y) :
    ∃ u ∈ T, (P,y) ∈ C.right (sectionAt B C u) := by
  obtain ⟨p,hp,hfit⟩ := parent
  obtain ⟨x,hx,he⟩ := hp.2.2 y hfit
  obtain ⟨u,hu,hxu⟩ := cover x hx.1
  have prev := (survives B C x v.val).mp hx.2
  have lt : u.val < v.val := earlier u hu
  have hs : x ∈ sectionAt B C u :=
    ⟨hxu, (survives B C x _).mpr (fun i hi => prev i (hi.trans lt))⟩
  refine ⟨u,hu,?_⟩
  by_contra hm
  exact miss u hu ((covered_iff B C _ _ _).mpr
    (C.cover _ x P y hs he (prev u lt) hm))

theorem root_hole {P : Finset (I × Q)} {y : Table I Q} {v : Fin s}
    (full : B v = Set.univ) (miss : ¬ Covered B C P v y) :
    (∃ u : Fin s, y ∈ C.left (sectionAt B C u)) ∨ (P,y) ∈ C.right (sectionAt B C v) := by
  by_cases h : ∃ u : Fin s, y ∈ C.left (sectionAt B C u)
  · exact .inl h
  push Not at h
  have hs : y ∈ sectionAt B C v :=
    ⟨by rw [full]; trivial, (survives B C y _).mpr (fun i _ => h i)⟩
  right
  by_contra hm
  exact miss ((covered_iff B C _ _ _).mpr (C.cover _ y P y hs (fun _ _ => rfl) (h v) hm))

end
end PCAll.Pruning
