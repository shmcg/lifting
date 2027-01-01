module
public import Lifting.Cycle.SixMass

/-!
# A five-term expansion for the six-line cycle distribution

Coefficients are functions of the requested bit. This lets us absorb
the orientation of each occurrence of a column pair into that bit.
-/
@[expose] public section
noncomputable section
namespace AlgebraicCycle.Six
open Finset

variable {I X Y K : Type*} [Field K] {g : X → Y → Bool}

def e (_ : RowLabel I) (i x : Fin 3) : K := if i = 0 ∨ i = x then 1 else 0
def ed (_ : RowLabel I) (i x : Fin 3) : K :=
  if i = x then 1 else if x = 0 then -1 else 0

/-- At level zero use two point masses. The right mask selects only the
first column, so the second basis function never occurs in a nonzero term. -/
def h (b : ColLabel I) (i y : Bool) : K :=
  if b.2 = 0 then (if i = y then 1 else 0)
  else if y then 1 else if i then -1 else 0

def hd (b : ColLabel I) (i y : Bool) : K :=
  if b.2 = 0 then (if i = y then 1 else 0)
  else if i then (if y then 0 else -1) else 1

theorem e_dual (a : RowLabel I) (i j : Fin 3) :
    (∑ x, (ed a i x : K) * e a j x) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three, ed, e]

theorem h_dual (b : ColLabel I) (i j : Bool) :
    (∑ y, (hd b i y : K) * h b j y) = if i = j then 1 else 0 := by
  by_cases hb : b.2 = 0 <;> cases i <;> cases j <;> norm_num [Fintype.sum_bool, hd, h, hb]

def lm (s : Sample I) (u : Fin 3) : K :=
  if rt s = 0 then 1
  else if rt s = 1 then (if u = 1 then 1 else -1)
  else if u = 1 then 0 else if u = 2 then 1 else -1

def rm (s : Sample I) (v : Bool) : K :=
  if rt s = 0 then 1
  else if s.2 = 4 then (if v then 0 else 1)
  else if v then 1 else -1

/-- With w the oriented bit and Z=w−1, the two coefficients are
−1−2Z = 1−2w and Z. On the incoming edge, multiply by 1−m. -/
def coeff (s : Sample I) (k : Fin 5) (w : Bool) : K :=
  let A : K := if w then -1 else 1
  let B : K := if w then 0 else -1
  if k = 0 then 1
  else if s.2 = 4 then (if k = 1 then B else 0)
  else if k = 1 then A
  else if k = 2 then B
  else if usesNext s.2 then (if k = 3 then -A else -B)
  else 0

def oriented (s : Sample I) (u : Fin 3) (v : Bool) : Bool :=
  v ^^ decide (u = if usesNext s.2 then (2 : Fin 3) else 1)

set_option maxHeartbeats 3000000 in
theorem sixLines (p : Equiv.Perm I) (s : Sample I) (u : Fin 3) (v w : Bool) :
    (if oriented s u v = w then (lm s u : K) * rm s v else 0) =
      ∑ k : Fin 5, coeff s k w * ((e (row s) (ri s k) u : K) * h (col p s) (ci s k) v) := by
  rcases s with ⟨a,r⟩
  fin_cases r <;> fin_cases u <;> cases v <;> cases w <;>
    simp +decide [Fin.sum_univ_five, lm, rm, oriented, coeff, rt, ct, ri, ci, col, e, h,
      usesNext]

def flip (c : Cycle g I) (s : Sample I) := if usesNext s.2 then c.q s.1 else c.p s.1

theorem masked (c : Cycle g I) (s : Sample I) (u : Fin 3) (v z : Bool) :
    (if g (c.row s.1 u) (c.col (col c.next s).1 v) = z then (lm s u : K) * rm s v else 0) =
      if oriented s u v = (z ^^ flip c s) then (lm s u : K) * rm s v else 0 := by
  have cancel (b t : Bool) : (b ^^ t) = z ↔ b = (z ^^ t) := by
    cases b <;> cases z <;> cases t <;> decide
  by_cases hp : usesNext s.2 = true
  · by_cases hu : u = 1
    · have hzero : (lm s u : K) = 0 := by
        rcases s with ⟨a,r⟩
        simp only [usesNext, decide_eq_true_eq] at hp
        rcases hp with h | h <;> change r = _ at h <;> subst r <;> simp [hu, lm, rt]
      simp [hzero]
    · simp only [col, hp, ↓reduceIte, c.second _ _ _ hu, oriented, flip, cancel]
  · simp only [col, hp, Bool.false_eq_true, ↓reduceIte, c.first, oriented, flip, cancel]

/-- Realization of the local criterion by any finite cycle. -/
def scheme (K : Type*) [Field K] [Fintype I] [DecidableEq I]
    {l : ℝ} (hl : 1 < l) (he : l^15 = l^3 + 1) (c : Cycle g I) :
    Scheme g K l (I × Fin 6) (I × Bool) (I × Fin 3) (Fin 5) where
  wt := wt l
  pos := wt_pos hl
  left := row
  right := col c.next
  row := fun a => c.row a.1
  col := fun b => c.col b.1
  ri := ri
  ci := ci
  μ := μ l
  ν := ν l
  row_law := row_law l
  col_law := col_law he c.next
  gain := gain hl c.next
  e := e
  ed := ed
  h := h
  hd := hd
  e_dual := e_dual
  h_dual := h_dual
  lm := lm
  rm := rm
  coef := fun s k z => coeff s k (z ^^ flip c s)
  target := by intros; simp [coeff]
  identity := fun s u v z => (masked c s u v z).trans (sixLines c.next s u v _)

end AlgebraicCycle.Six
