import Quantum.Coins
noncomputable section
namespace Quantum
open Finset Balanced Balanced.Swap Real
set_option maxHeartbeats 1100000
variable {n q : ℕ} {I Z : Type} [Fintype I] [Fintype Z] [DecidableEq Z]
private lemma orthMasks (z t : Word n) :
    (∑ s : Masks n, chi s z * chi s t) =
      if z = t then (Fintype.card (Word n) : ℝ) else 0 := by
  let f := fun (i : Fin n) => sgn (z i) * sgn (t i)
  have he (i : Fin n) : f i + 1 = if z i = t i then 2 else 0 := by
    cases hz : z i <;> cases ht : t i <;> norm_num [f, sgn, hz, ht]
  have hs : (∑ s : Masks n, chi s z * chi s t) = ∏ i, (f i + 1) := by
    simpa only [chi, ← prod_mul_distrib, prod_const_one, mul_one] using
      (Fintype.prod_add f (fun _ => 1)).symm
  rw [hs]
  simp_rw [he]
  split
  · next h => subst t; simp [Word]
  · next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    exact ite_eq_right hi
def basis (z : Word n) : Vec (Word n) := fun t => if t = z then 1 else 0
lemma basisIp (z t : Word n) : ip (basis z) (basis t) = if z = t then 1 else 0 := by
  simp [basis,ip,eq_comm]
lemma readAll (n : ℕ) : Run n n basis := by
  let N := (Fintype.card (Word n) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  let u : Vec (Masks n) := fun _ => √(N⁻¹)
  have he (z t : Word n) :
      ip (fun i => u i * chi i z) (fun i => u i * chi i t) = ip (basis z) (basis t) := by
    rw [basisIp]
    simp only [ip,mul_mul_mul_comm (√(N⁻¹)) _ (√(N⁻¹)),u,← sq,sq_sqrt (by positivity : 0 ≤ N⁻¹),
      ← Finset.mul_sum,orthMasks]
    split
    · exact inv_mul_cancel₀ hn.ne'
    · exact mul_zero _
  have hv : ip u u = 1 := by
    let z : Word n := fun _ => false
    have h := he z z
    rw [basisIp,ite_eq_left rfl] at h
    simpa only [ip,mul_mul_mul_comm (u _) _ (u _),← sq,chiSq,mul_one] using h
  have h := (Run.start u hv).phase (k:=n) id (fun i => by simpa using card_le_univ i)
  rw [zero_add] at h
  exact h.free he
omit [Fintype Z] in
lemma Samples.cap {p : Word n → Z → ℝ} {ε : ℝ} (h : Samples q p ε) :
    Samples (min n q) p ε := by
  rcases le_total q n with hq|hn
  · rwa [min_eq_right hq]
  rw [min_eq_left hn]
  obtain ⟨J,_,x,l,hx,he⟩ := h
  let y (z : Word n) (i : Word n × J) := basis z i.1 * x z i.2
  have hy : Run n n y := by
    apply (readAll n).free
    intro z t
    have h' : ip (y z) (y t) = ip (basis z) (basis t) * ip (x z) (x t) := by
      simp only [ip,y,Fintype.sum_prod_type,Finset.sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [h',basisIp]
    split
    · subst t; rw [hx.unit,mul_one]
    · rw [zero_mul]
  refine ⟨_,inferInstance,_,fun i => l i.2,hy,fun z s => ?_⟩
  have eq (a : Z) : prob (y z) (fun i => l i.2) a = prob (x z) l a := by
    rw [prob,Fintype.sum_prod_type,sum_eq_single_of_mem z (mem_univ _)]
    · simp [prob,y,basis]
    · intro b _ hb; simp [y,basis,hb]
  simp_rw [eq]; exact he z s
end Quantum
