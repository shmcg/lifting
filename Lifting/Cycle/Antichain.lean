module

public import Lifting.Cycle.Balanced

/-!
# Connected color graphs with incomparable neighborhoods

A disjoint pair of rows in either color gives an induced path on seven
vertices. Otherwise every row pair shares both colors, so alternating
column pairs have predecessors. This proves Proposition 7 without assuming
that any of the row or column densities are one half.
-/

@[expose] public section
namespace AlgebraicCycle

variable {X Y : Type*}

/-- Connectivity of the bipartite graph of entries of color `s`, in cut form.
A two-coloring of the vertices constant along edges is constant across the
entire bipartition, including any isolated vertices. -/
def ColorConnected (g : X → Y → Bool) (s : Bool) : Prop :=
  ∀ (U : X → Prop) (V : Y → Prop),
    (∀ x y, g x y = s → (U x ↔ V y)) → ∀ x y, U x ↔ V y

/-- The 1-neighborhoods form an antichain, with duplicate rows allowed. -/
def Incomparable (g : X → Y → Bool) : Prop :=
  ∀ x x', (∀ y, g x y = true → g x' y = true) → g x = g x'

variable {g : X → Y → Bool}

private theorem every_row [Nonempty Y] {s : Bool} (h : ColorConnected g s) (x : X) :
    ∃ y, g x y = s := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  by_contra! he
  refine (h (fun u => u = x) (fun _ => False) ?_ x y).mp rfl
  exact fun u v huv => iff_false_intro (fun hux => he v (hux ▸ huv))

private theorem every_column [Nonempty X] {s : Bool} (h : ColorConnected g s) (y : Y) :
    ∃ x, g x y = s := by
  obtain ⟨x⟩ := ‹Nonempty X›
  by_contra! he
  refine (h (fun _ => False) (fun v => v = y) ?_ x y).mpr rfl
  exact fun u v huv => (iff_false_intro (fun (hvy : v = y) => he u (hvy ▸ huv))).symm

private theorem rev01 (ha : Incomparable g) {x x' : X} {y : Y}
    (h : g x y = false) (h' : g x' y = true) :
    ∃ z, g x z = true ∧ g x' z = false := by
  by_contra! no
  have e := congrFun (ha x x' (fun z hz => by simpa using no z hz)) y
  simp [h,h'] at e

private theorem reverse_pair (ha : Incomparable g) {x x' : X} {y : Y}
    (hne : g x y ≠ g x' y) :
    ∃ z, g x z = g x' y ∧ g x' z = g x y := by
  cases hy : g x y <;> cases hy' : g x' y
  · exact (hne (hy.trans hy'.symm)).elim
  · exact rev01 ha hy hy'
  · obtain ⟨z,h,h'⟩ := rev01 ha hy' hy
    exact ⟨z,h',h⟩
  · exact (hne (hy.trans hy'.symm)).elim

private def share (g : X → Y → Bool) (s : Bool) (x y : X) : Prop :=
  ∃ c, g x c = s ∧ g y c = s

/-- If sharing a neighbor were transitive, connectivity would make all
rows share a neighbor. Thus a disjoint pair supplies a length-two path
whose endpoints are still disjoint. -/
private theorem fork [Nonempty Y] {s : Bool} (hc : ColorConnected g s)
    (h : ¬ ∀ x z, share g s x z) :
    ∃ a b c, share g s a b ∧ share g s b c ∧ ¬ share g s a c := by
  by_contra! ht
  apply h
  intro x z
  let U : X → Prop := share g s x
  let V : Y → Prop := fun y => ∃ w, U w ∧ g w y = s
  have hcut := hc U V (fun u y hu => by
    constructor
    · exact fun h => ⟨u,h,hu⟩
    · rintro ⟨w,hw,hw'⟩
      exact ht x w u hw ⟨y,hw',hu⟩)
  obtain ⟨y,hy⟩ := every_row hc x
  exact (hcut z y).mpr ((hcut x y).mp ⟨y,hy,hy⟩)

private theorem path_cycle {s : Bool} {a b c : X} {u v w t : Y}
    (au : g a u = s)  (av : g a v = s)  (aw : g a w = !s) (at' : g a t = !s)
    (bu : g b u = !s) (bv : g b v = s)  (bw : g b w = s)  (bt : g b t = !s)
    (cu : g c u = !s) (cv : g c v = !s) (cw : g c w = s)  (ct : g c t = s) :
    Nonempty (Cycle g (Fin 2)) := by
  refine ⟨⟨Equiv.swap 0 1, ![![a,c,b],![b,a,c]],
    ![fun h => if h then v else t, fun h => if h then u else w],
    ![!s,s], fun _ => !s, ?_, ?_⟩⟩
  · intro i x y
    fin_cases i <;> fin_cases x <;> cases y <;>
      simp [at',av,ct,cv,bt,bv,bw,bu,aw,au,cw,cu]
  · intro i x y hx
    fin_cases i <;> fin_cases x <;> cases y <;>
      simp [at',av,ct,cv,bt,bv,bw,bu,aw,au,cw,cu] at *

private theorem cycle_disjoint [Nonempty Y] {s : Bool}
    (hc : ColorConnected g s) (ha : Incomparable g)
    (h : ¬ ∀ x z, share g s x z) : Nonempty (Cycle g (Fin 2)) := by
  obtain ⟨a,b,c,⟨v,av,bv⟩,⟨w,bw,cw⟩,hdis⟩ := fork hc h
  have left (y) (hy : g c y = s) : g a y = !s :=
    Bool.eq_not_of_ne (fun e => hdis ⟨y,e,hy⟩)
  have right (y) (hy : g a y = s) : g c y = !s :=
    Bool.eq_not_of_ne (fun e => hdis ⟨y,hy,e⟩)
  have aw := left w cw
  have cv := right v av
  obtain ⟨u,au,bu⟩ := reverse_pair ha (x := a) (x' := b) (y := w) (by simp [aw,bw])
  obtain ⟨t,ct,bt⟩ := reverse_pair ha (x := c) (x' := b) (y := v) (by simp [cv,bv])
  rw [bw] at au
  rw [aw] at bu
  rw [bv] at ct
  rw [cv] at bt
  exact path_cycle au av aw (left t ct) bu bv bw bt (right u au) cv cw ct

/-- Proposition 7. It suffices for both color graphs to be connected and
for each side to have no proper containment of 1-neighborhoods. -/
theorem cycle_of_antichain [Nonempty X] [Nonempty Y] [Fintype Y]
    (hc : ∀ s, ColorConnected g s)
    (hr : Incomparable g) (hk : Incomparable (Function.swap g)) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Cycle g (Fin m)) := by
  classical
  by_cases all : ∀ s x z, share g s x z
  · apply cycle_of_predecessors
    · obtain ⟨y⟩ := ‹Nonempty Y›
      obtain ⟨a,ha⟩ := every_column (hc false) y
      obtain ⟨b,hb⟩ := every_column (hc true) y
      obtain ⟨z,az,bz⟩ := rev01 hr ha hb
      obtain ⟨w,aw,bw⟩ := all true a b
      exact ⟨(y,z),a,b,ha,az,hb,bz,w,aw.trans bw.symm⟩
    · rintro q ⟨a,b,ha0,ha1,hb0,hb1,_⟩
      obtain ⟨y,ay,by'⟩ := all false a b
      obtain ⟨z,az,bz⟩ := all true a b
      obtain ⟨r,ry,rz⟩ := rev01 hk (x := y) (x' := z) (y := a) ay az
      obtain ⟨w,aw,rw'⟩ := all true a r
      exact ⟨(y,z),⟨a,r,ay,az,ry,rz,w,aw.trans rw'.symm⟩,
        a,r,b,ay,az,ry,rz,by',bz,ha0,ha1,hb0,hb1⟩
  · obtain ⟨s,h⟩ := not_forall.mp all
    exact ⟨2,by decide,cycle_disjoint (hc s) hr h⟩

/-- All 1-neighborhoods of the same size are incomparable. -/
theorem incomparable_of_regular [Fintype Y]
    (hr : ∀ x x', (Finset.univ.filter (g x ·)).card =
      (Finset.univ.filter (g x' ·)).card) : Incomparable g := by
  intro x x' h
  have hs : Finset.univ.filter (g x ·) ⊆ Finset.univ.filter (g x' ·) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h y (Finset.mem_filter.mp hy).2⟩
  have eq := Finset.eq_of_subset_of_card_le hs (hr x' x).le
  funext y
  have hiff : y ∈ Finset.univ.filter (g x ·) ↔ y ∈ Finset.univ.filter (g x' ·) := by rw [eq]
  simpa using hiff

theorem cycle_of_biregular [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y]
    (hc : ∀ s, ColorConnected g s)
    (hr : ∀ x x', (Finset.univ.filter (g x ·)).card = (Finset.univ.filter (g x' ·)).card)
    (hk : ∀ y y', (Finset.univ.filter (g · y)).card = (Finset.univ.filter (g · y')).card) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Cycle g (Fin m)) :=
  cycle_of_antichain hc (incomparable_of_regular hr)
    (incomparable_of_regular (g := Function.swap g) hk)

end AlgebraicCycle
