import PCProof.TseitinSigns
import PCProof.Basic

/-!
# Width-bounded Tseitin pseudoexpectation

Sum all the signed characters of small shores. Against a cylinder on the
coordinate set F, only terms with cut inside F survive. If a visible check
is violated, toggling that shore cancels all surviving terms. Otherwise
the cylinder has strictly positive weight. Thus vanishing is hereditary
under restrictions of total width at most d.
-/

namespace PCL.TS

open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (star : V → Finset I) (charge : V → ZMod 2)


def dual : ((I → Bool) → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ S ∈ small V, ∑ z, sign (parity star charge S z) * f z
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm .. 

omit [Fintype V] [DecidableEq V] in
lemma cancel_hidden (F : Finset I) (u : I → Bool) (S : Finset V)
    (h : ¬ cut star S ⊆ F) :
    ∑ z, sign (parity star charge S z) * cube ℚ F u z = 0 := by
  obtain ⟨e,he,hf⟩ := not_subset.mp h
  refine cancel _ (flipEdge e) _ (fun _ _ => mem_univ _) (flipEdge_flip e) ?_
  intro z _
  have heq : cube ℚ F u (flipEdge e z) = cube ℚ F u z := by
    have hsame : ∀ i ∈ F, flipEdge e z i = z i :=
      fun i hi => if_neg (show i ≠ e from fun hh => hf (hh ▸ hi))
    unfold cube
    congr 1
    apply propext
    exact forall_congr' fun i => forall_congr' fun hi => by rw [hsame i hi]
  rw [heq, parity_flip, sign_shift _ _ ((cut_mem ..).1 he), neg_mul]

lemma test_weight (F : Finset I) (u : I → Bool) :
    dual star charge (cube ℚ F u) =
      (∑ S ∈ visible star F, sign (parity star charge S u)) * ∑ z, cube ℚ F u z := by
  change (∑ S ∈ small V, ∑ z, sign (parity star charge S z) * cube ℚ F u z) = _
  unfold visible
  rw [sum_mul, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold cube
    split_ifs with hz
    · rw [parity_dep star charge S (z := z) (z' := u) (fun i hi => hz i (h hi))]
    · simp
  · exact cancel_hidden star charge F u S h

def Witness (F : Finset I) (u : I → Bool) : Prop :=
  ∃ S ∈ visible star F, parity star charge S u ≠ 0

lemma witness_zero {d : ℕ} (gap : ShoreGap star d) {F : Finset I} (hF : F.card ≤ d)
    {u : I → Bool} (hw : Witness star charge F u) :
    dual star charge (cube ℚ F u) = 0 := by
  obtain ⟨S,hS,hw⟩ := hw
  rw [test_weight, visible_cancel star charge gap hF u hS hw, zero_mul]

lemma zero_witness (hv : 4 ≤ Fintype.card V) (F : Finset I) (u : I → Bool)
    (hz : dual star charge (cube ℚ F u) = 0) :
    Witness star charge F u := by
  by_contra! h
  have good : ∀ S ∈ visible star F, parity star charge S u = 0 := by
    intro S hS
    exact not_ne_iff.mp fun h₀ => h ⟨S,hS,h₀⟩
  have hb : ∅ ∈ visible star F := by
    rw [visible_mem]
    exact ⟨by simp; omega, by simp [cut]⟩
  have h₁ : 0 < ∑ S ∈ visible star F, sign (parity star charge S u) := by
    apply sum_pos _ ⟨_,hb⟩
    intro S hS
    simp [good S hS, sign]
  have h₂ : 0 < ∑ z, cube ℚ F u z := by
    apply sum_pos' _ ⟨u,mem_univ _,by simp [cube]⟩
    intro i _
    unfold cube
    split <;> simp
  rw [test_weight] at hz
  exact (mul_pos h₁ h₂).ne' hz

lemma witness_mono {F G : Finset I} {u v : I → Bool}
    (hw : Witness star charge F u)
    (hfg : F ⊆ G) (he : ∀ i ∈ F, v i = u i) :
    Witness star charge G v := by
  obtain ⟨S,hS,hw⟩ := hw
  obtain ⟨h₁,h₂⟩ := (visible_mem ..).mp hS
  refine ⟨S,(visible_mem ..).mpr ⟨h₁,h₂.trans hfg⟩,?_⟩
  rw [parity_dep star charge S (z := v) (z' := u) (fun i hi => he i (h₂ hi))]
  exact hw

end PCL.TS
