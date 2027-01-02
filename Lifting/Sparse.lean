import Lifting.Sparse.Joint
import Lifting.Sparse.Examples

/-!
# Sparse sums of squares on arbitrary gadget fibers

The public statement below displays the unweighted root budget, sparse
approximation and exact shifted truncation together. See `sparse_table_iff`
for the graph characterization at PSD rank scale, and `joint_recovery`
for control of the union of supports in an arbitrary output law.
-/
noncomputable section
namespace Arbitrary.Sparse
open Balanced (Word fourier)
open Balanced.Swap (DegreeLT Mat)
open Balanced.Positive (cutFourier)
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Two-sided analytic recovery, including the two individual-support
conclusions. The witnesses for the three conclusions may differ. -/
theorem analytic_recovery (G : Gadget X Y) (hg : Combinatorial G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {n r : ℕ} (d : ℕ) (A : (Fin n → X) → Mat (Fin r)) (B : (Fin n → Y) → Mat (Fin r))
      {u v : ℝ}, (∀ x, (A x).PosSemidef) → (∀ y, (B y).PosSemidef) →
      (∀ x, (A x).trace ≤ u) → (∀ y, (B y).trace ≤ v) →
      let L := u * v
      let f := profile G (fun x y => (A x * B y).trace)
      let m := 1 + ⌈(9:ℝ)^d * Real.exp (c*d)⌉₊
      (∃ (J : Type) (_ : Fintype J) (p : J → Word n → ℝ),
        (∀ i, DegreeLT (d+1) (p i)) ∧
        (∑ i, (∑ s, |fourier (p i) s|)^2) ≤ C * 9^d * L ∧
        (∑ s, |fourier (fun z => f z - ∑ i, (p i z)^2) s|) ≤ C * Real.exp (-c*d) * L) ∧
      (∃ q, SparseSOS (d+1) m q ∧
        (∑ s, |fourier (fun z => f z - q z) s|) ≤ 2*C * Real.exp (-c*d) * L) ∧
      SparseSOS (d+1) m (fun z => cutFourier (2*d) f z + 2*C * Real.exp (-c*d) * L) := by
  obtain ⟨C,c,hC,hc,h⟩ := root_recovery G hg
  refine ⟨C,c,hC,hc,?_⟩
  intro n r d A B u v hA hB hu hv
  have hr := h d A B hA hB hu hv
  obtain ⟨x,y,_⟩ := G.onto false
  have hL := mul_nonneg ((hA (fun _ => x)).trace_nonneg.trans (hu _))
    ((hB (fun _ => y)).trace_nonneg.trans (hv _))
  refine ⟨?_,hr.sparse hC hc hL⟩
  obtain ⟨q,hq,he⟩ := hr
  obtain ⟨J,t,p,hp,hf,hb⟩ := hq.roots
  refine ⟨J,t,p,hp,hb,?_⟩
  simpa only [hf] using he

end Arbitrary.Sparse
