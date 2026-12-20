import PCProof.TseitinDual
import PCProof.Chi

/-!
# Local Fourier identities for the Tseitin functional

For a function supported on a set of variables F, only shores with cut inside
F contribute to the sum. Such a function can be multiplied by the sign of
any visible check at no cost. We also identify which Fourier coefficients
of the functional can be nonzero.
-/

namespace PCL.TS

open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (star : V → Finset I) (charge : V → ZMod 2)

omit [Fintype V] [DecidableEq V] in
private lemma cancel_outside (F : Finset I) (f : (I → Bool) → ℚ)
    (hdep : ∀ z z', (∀ i ∈ F, z i = z' i) → f z = f z')
    (S : Finset V) (h : ¬ cut star S ⊆ F) :
    ∑ z, sign (parity star charge S z) * f z = 0 := by
  obtain ⟨e,he,hf⟩ := not_subset.mp h
  refine cancel _ (flipEdge e) _ (fun _ _ => mem_univ _) (flipEdge_flip e) ?_
  intro z _
  have hsame : ∀ i ∈ F, flipEdge e z i = z i :=
    fun i hi => if_neg (show i ≠ e from fun hh => hf (hh ▸ hi))
  rw [hdep _ _ hsame, parity_flip, sign_shift _ _ ((cut_mem ..).1 he), neg_mul]

private lemma dual_visible (F : Finset I) (f : (I → Bool) → ℚ)
    (hdep : ∀ z z', (∀ i ∈ F, z i = z' i) → f z = f z') :
    dual star charge f =
      ∑ z, (∑ S ∈ visible star F, sign (parity star charge S z)) * f z := by
  change (∑ S ∈ small V, ∑ z, sign (parity star charge S z) * f z) = _
  simp only [sum_mul]
  rw [sum_comm (s := univ) (t := visible star F), visible, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rfl
  · exact cancel_outside star charge F f hdep S h

lemma dual_toggle {d : ℕ} (gap : ShoreGap star d) {F : Finset I} (hF : F.card ≤ d)
    {S : Finset V} (hS : S ∈ visible star F)
    (f : (I → Bool) → ℚ)
    (hdep : ∀ z z', (∀ i ∈ F, z i = z' i) → f z = f z') :
    dual star charge (fun z => sign (parity star charge S z) * f z) =
      dual star charge f := by
  have hsub := ((visible_mem ..).mp hS).2
  rw [dual_visible star charge F f hdep,
      dual_visible star charge F _ (fun z z' he => by
        rw [parity_dep star charge S (z := z) (z' := z') (fun i hi => he i (hsub hi)),
            hdep _ _ he])]
  apply sum_congr rfl
  intro z _
  by_cases hz : parity star charge S z = 0
  · simp [hz, sign]
  · simp [visible_cancel star charge gap hF z hS hz]

omit [Fintype I] [DecidableEq I] in
private lemma chi_agree (A : Finset I) (z z' : I → Bool) (he : ∀ i ∈ A, z i = z' i) :
    chi A z = chi A z' := by
  unfold chi
  congr 1
  exact sum_congr rfl fun i hi => by rw [he i hi]

private lemma chi_flip_neg (A : Finset I) {e : I} (he : e ∈ A) (z : I → Bool) :
    chi A (flipEdge e z) = -chi A z := by
  open scoped symmDiff in
    have h : A.erase e ∆ ({e} : Finset I) = A := by
      ext i
      by_cases hi : i = e
      · simp [mem_symmDiff, hi, he]
      · simp [mem_symmDiff, hi]
    have heq : chi (A.erase e) (flipEdge e z) = chi (A.erase e) z :=
      chi_agree _ _ _ (fun i hi => if_neg (mem_erase.mp hi).1)
    have hsplit (x : I → Bool) : chi A x = chi (A.erase e) x * chi {e} x := by
      rw [← chi_delta, h]
    rw [hsplit, hsplit z, heq, chi_singleton, chi_singleton]
    cases hz : z e <;> simp [flipEdge,hz]

lemma dual_chi_zero (A : Finset I) (h : ¬ ∃ S ∈ small V, cut star S = A) :
    dual star charge (chi A) = 0 := by
  change (∑ S ∈ small V, ∑ z, sign (parity star charge S z) * chi A z) = 0
  refine sum_eq_zero fun S hS => ?_
  by_cases hs : cut star S ⊆ A
  · have hn : ¬ A ⊆ cut star S := fun h' => h ⟨S, hS, Subset.antisymm hs h'⟩
    obtain ⟨e,he,hf⟩ := not_subset.mp hn
    refine cancel _ (flipEdge e) _ (fun _ _ => mem_univ _) (flipEdge_flip e) ?_
    intro z _
    have hcoeff : coeff star S e = 0 := not_ne_iff.mp (mt (cut_mem ..).mpr hf)
    rw [parity_flip, hcoeff, add_zero, chi_flip_neg A he, mul_neg]
  · exact cancel_outside star charge A (chi A) (chi_agree A) S hs

end PCL.TS
