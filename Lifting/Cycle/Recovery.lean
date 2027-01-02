module
public import Lifting.Cycle.Rank
public import Lifting.Cycle.Examples
public import Lifting.Cycle.Balanced

/-! # Simultaneous algebraic recovery on any cycle, in either orientation -/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open Finset FourBit.Algebra

variable {K : Type*} [Field K]

variable {X Y N J : Type*} [Fintype X] [Fintype Y] [Fintype N] [DecidableEq N]
  [Fintype J] {g : X → Y → Bool}

theorem profile_transpose (a : (N → X) → K) (c : (N → Y) → K)
    (M : (N → X) → (N → Y) → K) :
    profile g a c M = profile (fun y x => g x y) c a (fun y x => M x y) := by
  funext z
  unfold profile
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  exact mul_left_comm _ _ _

/-- The cycle base is independent of the size of the gadget and of the field. -/
def ell : ℝ := Six.root.choose
def gamma : ℝ := √ell
theorem ell_gt : 1 < ell := Six.root.choose_spec.1
theorem ell_eq : ell ^ 15 = ell ^ 3 + 1 := Six.root.choose_spec.2
theorem gamma_sq : gamma ^ 2 = ell := Real.sq_sqrt (zero_le_one.trans ell_gt.le)
theorem gamma_gt : 1 < gamma := by
  have hn : 0 ≤ gamma := Real.sqrt_nonneg _
  nlinarith [gamma_sq,ell_gt]
theorem gamma_pow : 2 < gamma ^ 27 := by
  have eq : (gamma ^ 27)^2 = ell^27 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, gamma_sq]
  have h := Six.pow_gt_four ell_gt ell_eq
  have hp : 0 < gamma ^ 27 := pow_pos (zero_lt_one.trans gamma_gt) _
  nlinarith

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The cycle case of simultaneous algebraic recovery. -/
theorem Cycle.weightedRank (C : Cycle g I) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (M : J → Matrix (N → X) (N → Y) K) : Recovered g gamma w M := by
  classical
  exact (Six.scheme K ell_gt ell_eq C).weightedRank ell_gt w hw M

theorem transpose_weightedRank (C : Cycle (fun y x => g x y) I)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (M : J → Matrix (N → X) (N → Y) K) :
    Recovered g gamma w M := by
  obtain ⟨c,a,hn,hb⟩ := C.weightedRank w hw (fun j => (M j).transpose)
  refine ⟨a,c,?_,?_⟩
  · rw [profile_transpose]
    exact hn
  · intro j d hd
    rw [profile_transpose (g := g) a c (M j)] at hd
    simpa only [Matrix.rank_transpose] using hb j d hd

theorem balanced_weightedRank [Nonempty X] [Nonempty Y] (hg : Balanced g)
    (hr : 2 ≤ (signMatrix g).rank) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (M : J → Matrix (N → X) (N → Y) K) : Recovered g gamma w M := by
  obtain ⟨m,hm,⟨C⟩⟩ := balanced_cycle hg hr
  let : NeZero m := ⟨hm.ne'⟩
  exact C.weightedRank w hw M

end AlgebraicCycle
