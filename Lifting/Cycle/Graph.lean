module
public import Lifting.Cycle.Characterization
public import Lifting.Cycle.Antichain

/-! # The directed graph on unordered column pairs

An edge may order the two pairs independently. A nonempty closed walk is
enough, even if a pair occurs more than once. This file proves the graph
formulation equivalent to the permutation witness used by the tensor proof.
-/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
variable {X Y : Type*} {g : X → Y → Bool}

/-- Both endpoints automatically consist of two distinct columns, since
the first row reads opposite bits on each pair. -/
def PairEdge (g : X → Y → Bool) (P Q : Set Y) : Prop :=
  ∃ u v w t, P = {u,v} ∧ Q = {w,t} ∧ Edge g (u,v) (w,t)

/-- A positive length closed walk in the directed graph. -/
def HasCycle (g : X → Y → Bool) : Prop :=
  ∃ n : ℕ, ∃ p : Fin (n+1) → Set Y, ∀ i, PairEdge g (p i) (p (finRotate (n+1) i))

theorem Cycle.hasCycle {I : Type*} [Fintype I] [Nonempty I] (C : Cycle g I) :
    HasCycle g := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨n,f,hf⟩ := cyclic_sequence C.next i₀
  refine ⟨n,fun i => {C.col (f i) false,C.col (f i) true},fun i => ?_⟩
  dsimp only
  rw [← hf]
  let j := f i
  refine ⟨C.col j (C.p j), C.col j (!(C.p j)), C.col (C.next j) (C.q j),
    C.col (C.next j) (!(C.q j)), ?_, ?_, C.row j 0,C.row j 1,C.row j 2,?_⟩
  · cases C.p j
    · rfl
    · exact Set.pair_comm _ _
  · cases C.q j
    · rfl
    · exact Set.pair_comm _ _
  · simp only [C.first, C.second j 0 _ (by decide), C.second j 2 _ (by decide)]
    cases C.p j <;> cases C.q j <;> decide

theorem HasCycle.witness (hc : HasCycle g) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Cycle g (Fin m)) := by
  classical
  obtain ⟨n,p,h⟩ := hc
  unfold PairEdge at h
  choose u v w t hp hq he using h
  let next := finRotate (n+1)
  have align (i) : ∃ b : Bool, w i = (if b then v (next i) else u (next i)) ∧
      t i = (if b then u (next i) else v (next i)) := by
    have hh : ({w i, t i} : Set Y) = {u (next i),v (next i)} := (hq i).symm.trans (hp _)
    rcases Set.pair_eq_pair_iff.mp hh with e | e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  choose b hw ht using align
  unfold Edge at he
  choose a r z he using he
  refine ⟨n+1,Nat.succ_pos _,⟨⟨next,fun i => ![a i,r i,z i],
    fun i x => if x then v i else u i,fun _ => false,b,?_,?_⟩⟩⟩
  · intro i s x
    obtain ⟨ha,hA,hr,hR,hz,hZ,_⟩ := he i
    fin_cases s <;> cases x <;> first | exact ha | exact hA | exact hr | exact hR | exact hz | exact hZ
  · intro i s x hs
    obtain ⟨_,_,_,_,_,_,ha,hA,hz,hZ⟩ := he i
    simp only [hw,ht] at ha hA hz hZ
    cases hb : b i <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at ha hA hz hZ <;>
      fin_cases s <;> cases x <;> first | exact ha | exact hA | exact hz | exact hZ | exact (hs rfl).elim

theorem hasCycle_iff :
    HasCycle g ↔ ∃ m : ℕ, 0 < m ∧ Nonempty (Cycle g (Fin m)) := by
  refine ⟨HasCycle.witness,?_⟩
  rintro ⟨m,hm,⟨C⟩⟩
  let : NeZero m := ⟨hm.ne'⟩
  exact C.hasCycle

variable [Fintype X] [Fintype Y]

/-- The paper's cycle criterion, including transposition. -/
theorem cycle_recovery {N J K : Type*} [Fintype N] [DecidableEq N] [Fintype J] [Field K]
    (hg : HasCycle g ∨ HasCycle (Function.swap g)) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (M : J → Matrix (N → X) (N → Y) K) :
    Recovered g gamma w M := by
  rcases hg with h|h
  · obtain ⟨m,hm,⟨C⟩⟩ := h.witness
    let : NeZero m := ⟨hm.ne'⟩
    exact C.weightedRank w hw M
  · obtain ⟨m,hm,⟨C⟩⟩ := h.witness
    let : NeZero m := ⟨hm.ne'⟩
    exact transpose_weightedRank C w hw M

theorem cycle_lifting (hg : HasCycle g ∨ HasCycle (Function.swap g))
    (K : Type*) [Field K] :
    Weighted g K gamma ∧ TilingBound g K gamma ∧ CommBound g K (1 / 27) := by
  have hw : Weighted g K gamma := by
    intro N J _ _ _ w h M
    exact cycle_recovery hg w (fun i => (h i).le) M
  refine ⟨hw, hw.tiling, ?_⟩
  rw [show (1 / 27 : ℝ) = (1 / ((27 : ℕ) : ℝ)) by norm_num]
  exact TilingBound.communication hw.tiling gamma_gt gamma_pow

theorem balanced_cycle_iff [Nonempty X] [Nonempty Y] (hg : Balanced g) :
    HasCycle g ↔ 2 ≤ (signMatrix g).rank := by
  constructor
  · intro h
    have hw : Weighted g ℝ gamma := (cycle_lifting (Or.inl h) ℝ).1
    exact ((balanced_characterization hg ℝ).1).mpr hw
  · exact fun hr => hasCycle_iff.mpr (balanced_cycle hg hr)

end AlgebraicCycle
