module
public import Lifting.Cycle.Six

/-! # The path gadget, a cycle without a path, and a numerical bound -/

@[expose] public section
noncomputable section
namespace AlgebraicCycle

/-- The squared base yields a slightly stronger lower bound than one bit
of communication per twenty-seven degrees. -/
theorem Six.pow_gt_four {l : ℝ} (hl : 1 < l) (he : l^15 = l^3 + 1) :
    4 < l^27 := by
  have h : 1 < l^3 := one_lt_pow₀ hl (by decide)
  apply lt_of_mul_lt_mul_right _ (zero_le_one.trans h.le)
  calc
    4 * l^3 < (l^3 + 1)^2 := by nlinarith [sq_pos_of_pos (sub_pos.mpr h)]
    _ = l^27 * l^3 := by rw [← he]; ring

namespace Examples

def path : Fin 3 → Fin 4 → Bool :=
  ![![true, true, false, false], ![false, true, true, false], ![false, false, true, true]]

/-- Numbering columns from zero, alternate (1,3) with (0,2). -/
def pathCycle : Cycle path Bool where
  next := Equiv.swap false true
  row i := if i then ![1,0,2] else ![0,2,1]
  col i h := if i then (if h then 2 else 0) else (if h then 3 else 1)
  p i := !i
  q _ := true
  first := by decide
  second := by decide

def exampleTable : Fin 6 → Fin 7 → Bool :=
  ![![true, false, true, false, false, false, false],
    ![true, false, false, false, false, true, false],
    ![true, true, true, true, false, false, true],
    ![true, true, true, false, true, false, false],
    ![true, true, true, true, false, true, false],
    ![false, true, true, false, false, true, false]]

def exampleCycle : Cycle exampleTable (Fin 4) where
  next := ⟨![1,2,3,0], ![3,0,1,2], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩
  row := ![![0,5,1], ![2,1,3], ![4,3,2], ![1,2,5]]
  col i h := if h then ![1,5,4,6] i else ![0,2,3,5] i
  p _ := true
  q _ := true
  first := by decide
  second := by decide

/-- A restriction to the path, allowing arbitrary row and column orders
and optional complementation. No injectivity premise is needed. -/
def PathIn {X Y : Type*} (g : X → Y → Bool) : Prop :=
  ∃ (x : Fin 3 → X) (y : Fin 4 → Y) (s : Bool),
    ∀ i j, g (x i) (y j) = (path i j ^^ s)

private theorem no_path_of_triples {X Y : Type*} {g : X → Y → Bool}
    (h : ∀ (a b c : X) (s : Bool), ¬ ∀ j : Fin 4, ∃ y,
      g a y = (path 0 j ^^ s) ∧ g b y = (path 1 j ^^ s) ∧ g c y = (path 2 j ^^ s)) :
    ¬ PathIn g := by
  rintro ⟨x, y, s, e⟩
  exact h (x 0) (x 1) (x 2) s (fun j => ⟨y j, e 0 j, e 1 j, e 2 j⟩)

set_option maxHeartbeats 4000000 in
theorem example_no_path : ¬ PathIn exampleTable := by
  apply no_path_of_triples
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem transpose_no_path : ¬ PathIn (fun i j => exampleTable j i) := by
  apply no_path_of_triples
  decide +kernel

end Examples
end AlgebraicCycle
