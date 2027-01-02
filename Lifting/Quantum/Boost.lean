import Lifting.Quantum.Entangled
/-! Independent repetitions with majority decoding in the same query model. -/
noncomputable section
namespace Quantum
open Finset Balanced
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {n q p : ℕ} {I J : Type} [Fintype I] [Fintype J]

def times (x : Vec I) (y : Vec J) : Vec (I × J) := fun i => x i.1 * y i.2
lemma timesIp (x u : Vec I) (y v : Vec J) :
    ip (times x y) (times u v) = ip x u * ip y v := by
  simp only [ip,times,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma Run.times {x : Word n → Vec I} {y : Word n → Vec J}
    (hx : Run n q x) (hy : Run n p y) :
    Run n (q+p) (fun z => Quantum.times (x z) (y z)) := by
  induction hy with
  | start v hv =>
    rw [Nat.add_zero]
    apply hx.free
    intro z t; rw [timesIp,hv,mul_one]
  | free _ hh ih =>
    apply ih.free
    intro z t; rw [timesIp,timesIp,hh]
  | phase _ s hs ih =>
    rw [← Nat.add_assoc]
    simpa only [Quantum.times,mul_assoc] using! ih.phase (fun i => s i.2) (fun i => hs i.2)
def vote (a b c : Bool) := if a = b then a else c
lemma majority (x : Vec I) (l : I → Bool) (a : Bool) (hx : ip x x = 1) :
    prob (times x (times x x)) (fun i => vote (l i.1) (l i.2.1) (l i.2.2)) a =
      3*(prob x l a)^2 - 2*(prob x l a)^3 := by
  let v (i : I) := if l i = a then x i ^ 2 else 0
  have he (i j k : I) :
      (if vote (l i) (l j) (l k) = a then (x i * (x j * x k))^2 else 0) =
        v i*v j*(x k*x k) + v i*(x j*x j)*v k + (x i*x i)*v j*v k - 2*v i*v j*v k := by
    unfold v vote
    cases l i <;> cases l j <;> cases l k <;> cases a <;> norm_num <;> ring
  simp only [prob,times,Fintype.sum_prod_type,he,sum_add_distrib,sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul]
  change _ = 3*(∑ i, v i)^2 - 2*(∑ i, v i)^3
  unfold ip at hx
  rw [hx]; ring

lemma boost {f : Word n → Bool} {S : Set (Word n)}
    (h : Decides f S (5/8) q) : Decides f S (2/3) (q+(q+q)) := by
  obtain ⟨I,_,x,l,hx,he⟩ := h
  refine ⟨_,inferInstance,_,fun i => vote (l i.1) (l i.2.1) (l i.2.2),
    hx.times (hx.times hx),fun z hz => ?_⟩
  rw [majority _ _ _ (hx.unit _)]
  have h1 : prob (x z) l (f z) ≤ 1 := by
    rw [← hx.unit z]
    exact sum_le_sum fun i _ => by split <;> nlinarith [sq_nonneg (x z i)]
  let t := prob (x z) l (f z)
  have ha : 5/8 ≤ t := he z hz
  have hb : t ≤ 1 := h1
  have hc : 0 ≤ 3*(t+5/8) - 2*(t^2+t*(5/8)+(5/8)^2) := by nlinarith
  change 2/3 ≤ 3*t^2-2*t^3
  linarith only [mul_nonneg (sub_nonneg.mpr ha) hc]
end Quantum
