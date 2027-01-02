import Lifting.Sampling.Factors
import Lifting.Sampling.Trim
import Lifting.Sampling.Cutoff
import Lifting.Sampling.Costs

/-!
# Recovering a joint-support SOS from an approximate sampler

The target only needs uniform marginals. The sampler may have arbitrary
marginals. Its real amplitude gives trace-normalized PSD factors, which
are trimmed before applying the sparse analytic recovery theorem.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset Matrix
open Balanced (Word)
open Balanced.Swap (Mat)
open Arbitrary.Sparse
open scoped MatrixOrder

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {q n : ℕ} (G : Gadget X Y)

theorem CanSample.factors {P : X → Y → ℝ} (h : CanSample q P) :
    ∃ (r : ℕ) (A : X → Mat (Fin r)) (B : Y → Mat (Fin r)),
      r ≤ 2 * 2^q ∧ (∀ x, (A x).PosSemidef) ∧ (∀ y, (B y).PosSemidef) ∧
      (∀ x y, (A x * B y).trace = P x y) ∧
      (∑ x, (A x).trace) = 1 ∧ (∑ y, (B y).trace) = (r:ℝ) := by
  obtain ⟨I,J,_,_,D,x,y,hr,ht,rfl⟩ := h.amplitude
  obtain ⟨A,B,hA,hB,he,h1,h2⟩ := amplitude_factors D x y ht
  exact ⟨D.rank,A,B,hr,hA,hB,he,h1,h2⟩

/-- Witness form of the sampling lower bound. This uses the actual number
of qubits of a protocol, before minimizing over protocols. -/
theorem recover_protocol (hg : Combinatorial G) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n q : ℕ} {P R : (Fin n → X) → (Fin n → Y) → ℝ}
      {ε η : ℝ}, Law₂ P → UniformMarginals P → CanSample q R → tv₂ P R ≤ ε →
      0 < η → η ≤ 1 →
      ∃ d m, Witness G .joint (push G P) (ε+η) d m ∧
        score d m ≤ K * ((q:ℝ) + lg (2/η)) := by
  obtain ⟨x,y,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  obtain ⟨C,c,hC,hc,hrec⟩ := root_recovery G hg
  obtain ⟨K,hK,hcut⟩ := recovery_cutoff hC hc
  refine ⟨K,hK,?_⟩
  intro n q P R ε η hP hU hR htv hη hu
  obtain ⟨r,A,B,hr,hA,hB,he,h1,h2⟩ := hR.factors
  have hR' : Law₂ R := ⟨hR.nonneg,hR.total⟩
  obtain ⟨A',B',ha,hb,hta,htb,hm,hov⟩ :=
    trim G (show 0 < 4/η by positivity) hP hR' htv hU hA hB he h1.le h2.le
  obtain ⟨d,hd,hcost⟩ := hcut q r η hη hu hr
  let f := profile G (fun x y => (A' x * B' y).trace)
  have hν := base_law G (n:=n)
  obtain ⟨g,hg',hgerr⟩ := (hrec d A' B' ha hb hta htb).joint (base G)
    hν.1 hν.2 (show 0 < η/8 by positivity)
  have herr : (∑ z, base G z * |f z - g z|) ≤ η/4 :=
    hgerr.trans (by linarith only [hd])
  obtain ⟨l,hl,hn,hlerr⟩ := normalize _ (push G P) f hν hm hg' (by positivity) herr
  refine ⟨d,_,⟨Nat.succ_pos _,l,hl,hn,?_⟩,hcost⟩
  have hdiv : 2/(4/η) = η/2 := by field_simp; ring
  rw [hdiv] at hov
  exact hlerr.trans (by unfold f; linarith only [hov])

/-- A uniform-marginal target with known gadget output law need not
be uniform inside its fibers. -/
theorem recover_uniform (hg : Combinatorial G) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {P : (Fin n → X) → (Fin n → Y) → ℝ}
      {ε η : ℝ}, Law₂ P → UniformMarginals P → 0 ≤ ε → 0 < η → η ≤ 1 →
      U G (push G P) (ε+η) ≤ K * ((Q P ε:ℝ) + lg (2/η)) := by
  obtain ⟨K,hK,h⟩ := recover_protocol G hg
  refine ⟨K,hK,?_⟩
  intro n P ε η hP hu hε hη hη'
  obtain ⟨R,hR,he⟩ := Q_attained hP hε
  obtain ⟨d,m,hw,hcost⟩ := h hP hu hR he hη hη'
  exact (cost_le G hw).trans hcost

/-- Recovery applied to the canonical uniform-fiber lift. -/
theorem protocol_to_joint (hg : Combinatorial G) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ} {p : Word n → ℝ} {ε η : ℝ},
      Law p → 0 ≤ ε → 0 < η → η ≤ 1 →
      U G p (ε+η) ≤ K * ((Q (lift G p) ε:ℝ) + lg (2/η)) := by
  let : Regular G := ((good_iff_combinatorial G).mpr hg).1
  obtain ⟨K,hK,h⟩ := recover_uniform G hg
  refine ⟨K,hK,?_⟩
  intro n p ε η hp hε hη hu
  simpa only [push_lift] using h (lift_law G hp) (lift_uniform G hp) hε hη hu

end Arbitrary.Sampling
