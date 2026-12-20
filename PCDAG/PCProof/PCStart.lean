import PCProof.Tseitin
import PCProof.Chi
import PCProof.PolySyntax

/-!
# Testing the initial lines against low-degree characters

Split a violated box along every unpinned coordinate of the test. The
character is constant on each refined box and the same violated check
persists. The combined width never exceeds the sum of the two widths.
-/

namespace PCL.TS
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (star : V → Finset I) (charge : V → ZMod 2)

omit [Fintype I] [DecidableEq I] in
lemma eval_box_cube (S : Finset I) (v z : I → Bool) :
    MvPolynomial.eval (fun i => if z i then (1 : ℚ) else 0) (boxPoly ℚ S v) =
      cube ℚ S v z := by
  unfold boxPoly cube
  rw [map_prod]
  split_ifs with h
  · apply prod_eq_one
    intro i hi
    cases e : v i <;> simp [h i hi,e]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨hs,hne⟩ := Classical.not_imp.mp hi
    apply prod_eq_zero hs
    cases e : v i <;> cases f : z i <;> simp_all

lemma witness_chi {d : ℕ} (gap : ShoreGap star d) (S T : Finset I)
    (hsize : (S ∪ T).card ≤ d) (v : I → Bool) (hw : Witness star charge S v) :
    dual star charge (fun z => chi T z * cube ℚ S v z) = 0 := by
  refine Finset.strongDownwardInductionOn (n := Fintype.card I)
    (p := fun A => (A ∪ T).card ≤ d → ∀ w, Witness star charge A w →
      dual star charge (fun z => chi T z * cube ℚ A w z) = 0)
    S ?_ (card_le_univ _) hsize v hw
  intro A ih _ hA w hw'
  by_cases hsub : T ⊆ A
  · have heq : (fun z => chi T z * cube ℚ A w z) = (chi T w) • cube ℚ A w := by
      funext z
      simp only [Pi.smul_apply,smul_eq_mul,cube]
      split_ifs with h
      · have hc : chi T z = chi T w := by
          unfold chi
          congr 1
          apply sum_congr rfl
          intro i hi
          rw [h i (hsub hi)]
        rw [hc]
      · simp
    rw [heq, map_smul, witness_zero star charge gap
      ((card_le_card subset_union_left).trans hA) hw', smul_zero]
  · obtain ⟨i,hi,hn⟩ := not_subset.mp hsub
    have hb : (insert i A ∪ T).card ≤ d := by
      rw [insert_union, insert_eq_of_mem (mem_union_right A hi)]
      exact hA
    have step (b : Bool) := ih (card_le_univ _) (ssubset_insert hn) hb
      (Function.update w i b) (witness_mono star charge hw' (subset_insert i A)
        (fun j hj => Function.update_of_ne (show j ≠ i by rintro rfl; exact hn hj) _ _))
    change dual star charge (chi T * cube ℚ A w) = 0
    rw [cube_split ℚ hn w, mul_add, map_add]
    exact (congrArg₂ (· + ·) (step true) (step false)).trans (add_zero _)

theorem start_dual {d : ℕ} (hv : 4 ≤ Fintype.card V) (gap : ShoreGap star (3*d))
    {S : Finset I} {v : I → Bool} (size : S.card ≤ d)
    (valid : ∃ a, ∀ z : I → Bool, (∀ i ∈ S, z i = v i) → Tseitin star charge z a)
    (T : Finset I) (ht : T.card ≤ d) :
    dual star charge (fun z : I → Bool => chi T z *
      MvPolynomial.eval (fun i => if z i then (1:ℚ) else 0) (boxPoly ℚ S v)) = 0 := by
  simp only [eval_box_cube]
  exact witness_chi star charge gap S T ((card_union_le S T).trans (by omega)) v
    (start_witness star charge hv valid)

end PCL.TS
