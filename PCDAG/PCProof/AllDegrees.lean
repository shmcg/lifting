import PCProof.PCFinal

/-!
# Lifting polynomial calculus degree to rectangle DAG size

One fixed Index alphabet works for all fields and all finite coordinate
sets. The parameter m is kept symbolic to avoid evaluating the alphabet
size during elaboration. See AllDegrees.md for the proof structure.
-/

namespace PCAll

/-- Keep the cube inference structure for projection through threshold blocks. -/
theorem all_degrees_cubes {I Z : Type} [Fintype I] [DecidableEq I]
    {R : (I → Bool) → Z → Prop} {s m : ℕ} (hm : m = 32768)
    (K : Type) [Field K] (P : Index (Fin (2*m*2^m)) R s) :
    PCL.Refutes K R (256 * logSize s) := by
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact pc_of_sampler_and_contraction K
    (Sampling.sampler (I := I) (Q := Fin m) (by rw [Fintype.card_fin, hm])) P
    (fun A => Markov.contraction A _)

/-- A size-s rectangle DAG for the lifted search problem yields a
syntactic PC derivation of 1 of degree at most 256 ⌈log₂(2s)⌉. -/
theorem all_degrees {I Z : Type} [Fintype I] [DecidableEq I]
    {R : (I → Bool) → Z → Prop} {s m : ℕ} (hm : m = 32768)
    (K : Type) [Field K] (P : Index (Fin (2*m*2^m)) R s) :
    PCL.PolynomialCalculus K R (256 * logSize s) 1 :=
  (all_degrees_cubes hm K P).toPolynomialCalculus

end PCAll
