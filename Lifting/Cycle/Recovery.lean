module
public import Lifting.Cycle.Degree
public import Lifting.Cycle.Examples
public import Lifting.Cycle.Balanced

/-! # Simultaneous algebraic recovery on any cycle, in either orientation -/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open Finset FourBit.Algebra

variable {K : Type*} [Field K]

/-- Rectangular version of FourBit.Algebra.rank_decompose. -/
theorem decompose {U V : Type*} [Fintype U] [Fintype V] (M : Matrix U V K) :
    ∃ (u : Fin M.rank → U → K) (v : Fin M.rank → V → K),
      ∀ x y, M x y = ∑ i, u i x * v i y := by
  classical
  rw [← M.finrank_span_range_col]
  let W := Submodule.span K (Set.range M.col)
  let B := Module.finBasis K W
  let c (y : V) : W := ⟨M.col y, Submodule.subset_span (Set.mem_range_self y)⟩
  refine ⟨fun i => (B i).val, fun i y => B.repr (c y) i, ?_⟩
  intro x y
  have h := congrArg (fun z : W => (z.val : U → K) x) (B.sum_repr (c y))
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, mul_comm] using! h.symm

variable {X Y N J : Type*} [Fintype X] [Fintype Y] [Fintype N] [DecidableEq N]
  [Fintype J] {g : X → Y → Bool} {l : ℝ}

/-- The same weights work for all matrices and all degree thresholds.
A nonzero polynomial of degree e fails to be below d exactly for d ≤ e.
The zero polynomial meets every threshold. -/
def Recovered (g : X → Y → Bool) (b : ℝ) (w : J → ℝ)
    (M : J → Matrix (N → X) (N → Y) K) : Prop :=
  ∃ (a : (N → X) → K) (c : (N → Y) → K),
    (∀ z, profile g a c (fun _ _ => 1) z = 1) ∧
    ∀ j d, ¬ below d (profile g a c (M j)) →
      w j * b ^ d ≤ ∑ i, w i * ((M i).rank : ℝ)

theorem Scheme.weightedRank {S A B T : Type*} [Fintype S] [Nonempty S]
    [Fintype A] [Fintype B] [Fintype T] [Zero T] [DecidableEq T] [DecidableEq A]
    [DecidableEq B] (D : Scheme g K l S A B T) (hl : 1 < l) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (M : J → Matrix (N → X) (N → Y) K) :
    Recovered g (√l) w M := by
  classical
  choose u v uv using fun j => decompose (M j)
  let H := Σ j : J, Fin (M j).rank
  obtain ⟨a,c,hn,hb⟩ := D.recover_products hl (fun t : H => w t.1)
    (fun t => hw t.1) (fun t => u t.1 t.2) (fun t => v t.1 t.2)
  refine ⟨a,c,hn,?_⟩
  intro j d hdeg
  have eq : profile g a c (M j) =
      ∑ i, profile g a c (fun x y => u j i x * v j i y) := by
    funext z
    have em : (M j : (N → X) → (N → Y) → K) =
        fun x y => ∑ i, u j i x * v j i y := funext fun x => funext fun y => uv j x y
    refine (congrArg (fun F => profile g a c F z) em).trans ?_
    rw [profile_sum g a c (fun i x y => u j i x * v j i y), Finset.sum_apply]
  have hi : ∃ i, ¬ below d (profile g a c (fun x y => u j i x * v j i y)) := by
    by_contra! hh
    apply hdeg
    rw [eq]
    exact Submodule.sum_mem _ fun i _ => hh i
  obtain ⟨i,hi⟩ := hi
  apply le_of_sq_le_sq _ (sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _))
  rw [mul_pow, ← pow_mul, Nat.mul_comm d, pow_mul, Real.sq_sqrt (zero_le_one.trans hl.le)]
  simpa [H,Fintype.sum_sigma,mul_comm] using hb ⟨j,i⟩ d hi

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
