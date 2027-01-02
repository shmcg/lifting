module

public import Lifting.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Choose

/-!
# From balanced, nonfactoring Boolean gadgets to column-pair cycles

A pair of columns is useful if two noncomplementary rows alternate on it.
In a balanced gadget each such pair has a predecessor of the same kind.
The finite orbit argument extracts a permutation of a nonempty index set.
All ranks in this file are ranks of **real** sign matrices.
-/

@[expose] public section
noncomputable section
open Finset
namespace AlgebraicCycle

variable {X Y : Type*}

def sign (b : Bool) : ℝ := if b then 1 else -1

def signMatrix (g : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => sign (g x y)

/-- Equal numbers of ones and zeros separately in each row and column. -/
def Balanced [Fintype X] [Fintype Y] (g : X → Y → Bool) : Prop :=
  (∀ x, (∑ y, signMatrix g x y) = 0) ∧ (∀ y, (∑ x, signMatrix g x y) = 0)

variable {g : X → Y → Bool}

theorem rank_le_one_of_factor [Fintype Y] (a : X → Bool) (b : Y → Bool)
    (hab : ∀ x y, g x y = (a x ^^ b y)) : (signMatrix g).rank ≤ 1 := by
  have hm : signMatrix g =
      Matrix.vecMulVec (fun x => -sign (a x)) (fun y => sign (b y)) := by
    ext x y
    simp only [signMatrix, Matrix.of_apply, Matrix.vecMulVec_apply, hab]
    cases a x <;> cases b y <;> norm_num [sign]
  rw [hm]
  exact Matrix.rank_vecMulVec_le _ _

private theorem xor_of_minor (u v w z : Bool)
    (h : sign u * sign z - sign v * sign w = 0) : u = ((v ^^ z) ^^ w) := by
  cases u <;> cases v <;> cases w <;> cases z <;> norm_num [sign] at *

/-- Recover the two local bits by fixing one row and one column.
A disagreement would give a nonsingular two-by-two real minor. -/
theorem factor_of_not_rank [Nonempty X] [Nonempty Y] [Fintype Y]
    (hr : ¬ 2 ≤ (signMatrix g).rank) :
    ∃ a : X → Bool, ∃ b : Y → Bool, ∀ x y, g x y = (a x ^^ b y) := by
  classical
  obtain ⟨u⟩ := ‹Nonempty X›
  obtain ⟨v⟩ := ‹Nonempty Y›
  refine ⟨fun x => g x v ^^ g u v, g u, fun x y => ?_⟩
  let A := (signMatrix g).submatrix ![x,u] ![y,v]
  have hd : A.det = 0 := by
    by_contra h
    apply hr
    have le : A.rank ≤ (signMatrix g).rank := Matrix.rank_submatrix_le _ _ _
    rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at le
  apply xor_of_minor
  rw [Matrix.det_fin_two] at hd
  exact hd

private theorem row_witnesses [Nonempty X] [Nonempty Y] [Fintype Y]
    (hr : 2 ≤ (signMatrix g).rank) :
    ∃ x x' : X, (∃ y, g x y ≠ g x' y) ∧ ∃ y, g x y = g x' y := by
  classical
  obtain ⟨u⟩ := ‹Nonempty X›
  obtain ⟨v⟩ := ‹Nonempty Y›
  by_contra! no
  have hf (x y) : g x y = ((g x v ^^ g u v) ^^ g u y) := by
    by_cases h : g x v = g u v
    · have e : g x y = g u y := by
        by_contra hne
        exact no x u ⟨y,hne⟩ v h
      simp [e,h]
    · have e : g x y ≠ g u y := no x u ⟨v,h⟩ y
      rw [Bool.eq_not_of_ne e, Bool.eq_not_of_ne h]
      cases g u v <;> cases g u y <;> rfl
  exact (show ¬ 2 ≤ (1 : ℕ) by decide)
    (hr.trans (rank_le_one_of_factor (fun x => g x v ^^ g u v) (g u) hf))

/-- Changing some coordinate strictly upwards between equal-sum rows
forces a strict change in the opposite direction somewhere. -/
private theorem cross [Fintype Y] {a b : Y → Bool}
    (ha : (∑ y, sign (a y)) = 0) (hb : (∑ y, sign (b y)) = 0)
    (hd : ∃ y, a y ≠ b y) : ∃ y, a y = false ∧ b y = true := by
  by_contra! h
  obtain ⟨y,hn⟩ := hd
  have hlt : (∑ i, sign (b i)) < ∑ i, sign (a i) := by
    apply sum_lt_sum
    · intro i _
      have hi := h i
      cases ea : a i <;> cases eb : b i <;> norm_num [sign]
      exact hi ea eb
    · refine ⟨y, mem_univ _, ?_⟩
      have hy := h y
      cases ea : a y <;> cases eb : b y <;> norm_num [sign] <;>
        first | exact hy ea eb | exact hn (ea.trans eb.symm)
  rw [ha, hb] at hlt
  exact lt_irrefl _ hlt

private theorem crossings [Fintype Y] {a b : Y → Bool}
    (ha : (∑ y, sign (a y)) = 0) (hb : (∑ y, sign (b y)) = 0)
    (hd : ∃ y, a y ≠ b y) :
    ∃ y z, a y = false ∧ a z = true ∧ b y = true ∧ b z = false := by
  obtain ⟨y,hy,hy'⟩ := cross ha hb hd
  obtain ⟨w,hw⟩ := hd
  obtain ⟨z,hz,hz'⟩ := cross hb ha ⟨w,Ne.symm hw⟩
  exact ⟨y,z,hy,hz',hy',hz⟩

/-- Ordered columns carrying alternating rows which also agree somewhere. -/
def Good (g : X → Y → Bool) (p : Y × Y) : Prop :=
  ∃ a b, g a p.1 = false ∧ g a p.2 = true ∧
         g b p.1 = true ∧ g b p.2 = false ∧ ∃ y, g a y = g b y

/-- An oriented instance of the cycle pattern, with both flips false. -/
def Edge (g : X → Y → Bool) (p q : Y × Y) : Prop :=
  ∃ a r b,
    g a p.1 = false ∧ g a p.2 = true ∧
    g r p.1 = true ∧ g r p.2 = false ∧
    g b p.1 = false ∧ g b p.2 = true ∧
    g a q.1 = false ∧ g a q.2 = true ∧
    g b q.1 = true ∧ g b q.2 = false

private theorem good_exists [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (hg : Balanced g) (hr : 2 ≤ (signMatrix g).rank) : ∃ p, Good g p := by
  obtain ⟨a,b,hd,he⟩ := row_witnesses hr
  obtain ⟨y,z,ay,az,by',bz⟩ := crossings (a := g a) (b := g b) (hg.1 a) (hg.1 b) hd
  exact ⟨(y,z),a,b,ay,az,by',bz,he⟩

private theorem good_predecessor [Fintype X] [Fintype Y]
    (hg : Balanced g) (q : Y × Y) (hq : Good g q) :
    ∃ p, Good g p ∧ Edge g p q := by
  obtain ⟨a,b,ha0,ha1,hb0,hb1,c,hc⟩ := hq
  have hneg : (∑ y, sign (!g b y)) = 0 := by
    have neg (y : Y) : sign (!g b y) = -sign (g b y) := by
      cases g b y <;> norm_num [sign]
    simp_rw [neg, sum_neg_distrib]
    exact neg_eq_zero.mpr (hg.1 b)
  obtain ⟨y,z,ay,az,by',bz⟩ := crossings (a := g a) (b := fun i => !g b i)
    (hg.1 a) hneg ⟨c,by simp [hc]⟩
  simp only [Bool.not_eq_true', Bool.not_eq_false'] at by' bz
  obtain ⟨r,rz,ry⟩ := cross (a := fun x => g x z) (b := fun x => g x y)
    (hg.2 z) (hg.2 y) ⟨a,by simp [az,ay]⟩
  refine ⟨(y,z), ?_, a,r,b,ay,az,ry,rz,by',bz,ha0,ha1,hb0,hb1⟩
  cases h : g r q.1
  · exact ⟨a,r,ay,az,ry,rz,q.1,ha0.trans h.symm⟩
  · exact ⟨b,r,by',bz,ry,rz,q.1,hb0.trans h.symm⟩

theorem cyclic_sequence {A : Type*} [Fintype A] (f : A → A) (x : A) :
    ∃ m : ℕ, ∃ p : Fin (m + 1) → A, ∀ i, f (p i) = p (finRotate (m + 1) i) := by
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (Fintype.card A + 1) => f^[n.val] x) (by simp)
  have period : ∃ m : ℕ, ∃ y, f^[m + 1] y = y := by
    have recur (a b : ℕ) (hlt : a < b) (he : f^[a] x = f^[b] x) :
        ∃ m : ℕ, ∃ y, f^[m + 1] y = y := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_lt hlt
      refine ⟨m,f^[a] x,?_⟩
      rw [← Function.iterate_add_apply, Nat.add_comm (m+1), ← Nat.add_assoc]
      exact he.symm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with h|h
    · exact recur _ _ h e
    · exact recur _ _ h e.symm
  obtain ⟨m,y,hy⟩ := period
  refine ⟨m,fun i => f^[i.val] y, fun i => ?_⟩
  change f (f^[i.val] y) = f^[(finRotate (m+1) i).val] y
  rw [finRotate_apply, Fin.val_add_one, ← Function.iterate_succ_apply' f i.val y]
  split
  · next h => simpa [h] using hy
  · rfl

/-- Read a periodic sequence of predecessors backwards to obtain a cycle. -/
theorem cycle_of_predecessors [Fintype Y]
    (initial : ∃ p, Good g p)
    (step : ∀ q, Good g q → ∃ p, Good g p ∧ Edge g p q) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Cycle g (Fin m)) := by
  classical
  obtain ⟨p,hp⟩ := initial
  have pred (q : {q // Good g q}) : ∃ p : {p // Good g p}, Edge g p.val q.val := by
    obtain ⟨r,hr,he⟩ := step q.val q.property
    exact ⟨⟨r,hr⟩,he⟩
  choose f hf using pred
  obtain ⟨m,c,hc⟩ := cyclic_sequence f ⟨p,hp⟩
  let next := (finRotate (m+1)).symm
  have edge (i : Fin (m+1)) : Edge g (c i).val (c (next i)).val := by
    have h := hf (c (next i))
    rw [hc, Equiv.apply_symm_apply] at h
    exact h
  unfold Edge at edge
  choose a r b he using edge
  refine ⟨m + 1, Nat.succ_pos _, ⟨⟨next, fun i => ![a i,r i,b i],
    fun i h => if h then (c i).val.2 else (c i).val.1, fun _ => false, fun _ => false,
    ?_, ?_⟩⟩⟩
  · intro i u h
    obtain ⟨ha,hA,hr,hR,hb,hB,_⟩ := he i
    fin_cases u <;> cases h <;> first | exact ha | exact hA | exact hr | exact hR | exact hb | exact hB
  · intro i u h hu
    obtain ⟨_,_,_,_,_,_,ha,hA,hb,hB⟩ := he i
    fin_cases u <;> cases h <;> first | exact ha | exact hA | exact hb | exact hB | exact (hu rfl).elim

/-- Balanced gadgets of real sign-matrix rank at least two admit cycles. -/
theorem balanced_cycle [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (hg : Balanced g) (hr : 2 ≤ (signMatrix g).rank) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Cycle g (Fin m)) :=
  cycle_of_predecessors (good_exists hg hr) (good_predecessor hg)

end AlgebraicCycle
