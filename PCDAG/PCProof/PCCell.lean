import PCProof.PCRecouple

/-! The reference laws and conditional channel on a single cell.
The right endpoint reports an independent dummy bit for an erased cell. -/
namespace PCAll.Cell
noncomputable section

def p : ℝ := 1/4096
def q : ℝ := 1/8
def h : ℝ := (q-p)/(1-p)

def forward (x : Bool) (y : Bool × Bool) : ℝ :=
  if y.1 then (if y.2 = x then p else 0) else (1-p)/2

def reverse (y : Bool × Bool) (x : Bool) : ℝ :=
  if y.1 then (if x = y.2 then 1 else 0) else 1/2

def between (x : Bool) (y : Bool × Bool) (w : Option Bool) : ℝ :=
  if y.1 then (if w = some x then 1 else 0)
  else if w = some x then h else if w = none then 1-h else 0

end
end PCAll.Cell
