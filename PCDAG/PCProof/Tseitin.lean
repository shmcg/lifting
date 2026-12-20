import PCProof.TseitinDual

/-!
# The Tseitin lower bound

Every derived cube has a violated cut on a small shore. The graph may be
disconnected. We select the charged vertex outside all small zero-cut shores
using the subgroup of such shores, avoiding a connectivity hypothesis.
-/

namespace PCL
open Finset TS
open scoped symmDiff
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable (star : V → Finset I) (charge : V → ZMod 2)

omit [Fintype V] [DecidableEq V] in
lemma TS.parity_iff (z : I → Bool) (v : V) :
    parity star charge {v} z ≠ 0 ↔ Tseitin star charge z v := by
  rw [TS.parity_singleton]
  exact (by decide : ∀ a b : ZMod 2, a + b ≠ 0 ↔ b ≠ a) _ _

lemma TS.start_witness (hv : 4 ≤ Fintype.card V) {F : Finset I} {u : I → Bool}
    (h : ∃ v, ∀ z : I → Bool, (∀ i ∈ F, z i = u i) → Tseitin star charge z v) :
    Witness star charge F u := by
  obtain ⟨v,hv'⟩ := h
  have wrong := (parity_iff star charge _ _).2 (hv' u (fun _ _ => rfl))
  refine ⟨{v}, (visible_mem ..).2 ⟨by simp; omega, ?_⟩, wrong⟩
  intro e he
  by_contra hf
  have hflip := (parity_iff star charge _ _).2 (hv' (flipEdge e u)
    (fun i hi => if_neg (show i ≠ e from fun h' => hf (h' ▸ hi))))
  rw [parity_flip] at hflip
  exact hflip ((by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0)
    _ _ wrong ((cut_mem ..).1 he))

theorem TS.derived_witness (hv : 4 ≤ Fintype.card V) {d : ℕ} (gap : ShoreGap star d)
    {F : Finset I} {u : I → Bool} (p : PC ℚ (Tseitin star charge) d F u) :
    Witness star charge F u := by
  induction p with
  | start _ valid => exact start_witness star charge hv valid
  | @step S v _ L base size sub agree _ eqn ih =>
    apply zero_witness star charge hv S v
    change cube ℚ S v ∈ LinearMap.ker (dual star charge)
    refine Submodule.span_le.mpr ?_ eqn
    rintro _ ⟨p,hp,rfl⟩
    exact witness_zero star charge gap (size p hp)
      (witness_mono star charge (ih p hp) (sub p hp) (agree p hp))

/-- A vertex outside all small shores of empty boundary exists because
otherwise exactly half those shores would contain each vertex. -/
theorem TS.choose_vertex (hv : 4 ≤ Fintype.card V) {d : ℕ} (gap : ShoreGap star d) :
    ∃ v, ∀ S ∈ visible star ∅, v ∉ S := by
  by_contra! h
  let C := visible star ∅
  let w (v : V) (S : Finset V) : ℕ := if v ∈ S then 1 else 0
  have avg (v : V) : 2 * (∑ S ∈ C, w v S) = C.card := by
    obtain ⟨T,hT,ht⟩ := h v
    have hperm : ∀ S ∈ C, S ∆ T ∈ C :=
      fun _ hs => visible_delta star gap (by simp) hs hT
    have hsum : (∑ S ∈ C, w v S) = ∑ S ∈ C, w v (S ∆ T) := by
      refine sum_nbij' (· ∆ T) (· ∆ T) hperm hperm (by simp) (by simp) ?_
      simp
    rw [two_mul]
    conv_lhs => rhs; rw [hsum]
    rw [← sum_add_distrib]
    have hval (S : Finset V) : w v S + w v (S ∆ T) = 1 := by
      by_cases hs : v ∈ S <;> simp [w, mem_symmDiff, hs, ht]
    simp [hval]
  have ht (S : Finset V) : ∑ v, w v S = S.card := by
    simp [w]
  have heq : 2 * (∑ S ∈ C, S.card) = Fintype.card V * C.card := by
    calc
      _ = 2 * (∑ S ∈ C, ∑ v, w v S) := by simp [ht]
      _ = _ := by rw [sum_comm, mul_sum]; simp [avg]
  have hn : (∅ : Finset V) ∈ C := (visible_mem ..).2 ⟨by simp; omega, by simp [cut]⟩
  have hlt : (∑ S ∈ C, 3 * S.card) < ∑ _S ∈ C, Fintype.card V :=
    sum_lt_sum_of_nonempty ⟨_,hn⟩ (fun _ hs => ((visible_mem ..).1 hs).1)
  rw [← mul_sum, sum_const, smul_eq_mul, mul_comm C.card] at hlt
  omega

/-- General cut formulation, allowing any charges consistent on all the
small sets with empty boundary. -/
theorem tseitin_lower (hv : 4 ≤ Fintype.card V) {d : ℕ} (gap : ShoreGap star d)
    (closed : ∀ S : Finset V, 3*S.card < Fintype.card V → cut star S = ∅ →
      ∑ v ∈ S, charge v = 0) :
    ¬Refutes ℚ (Tseitin star charge) d := by
  intro hp
  obtain ⟨S,hs,had⟩ := TS.derived_witness star charge hv gap hp
  obtain ⟨hs₁,hs₂⟩ := (TS.visible_mem ..).1 hs
  have he : cut star S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hi => notMem_empty _ (hs₂ hi)
  exact had (by simp [parity, closed S hs₁ he])

/-- For connected systems the degree lower bound is uniform in the charges. -/
theorem tseitin_lower_connected (hv : 4 ≤ Fintype.card V) {d : ℕ} (gap : ShoreGap star d)
    (conn : ∀ S : Finset V, cut star S = ∅ → S = ∅ ∨ S = univ) :
    ¬Refutes ℚ (Tseitin star charge) d := by
  apply tseitin_lower star charge hv gap
  intro S hS he
  rcases conn S he with rfl | rfl
  · simp
  · rw [card_univ] at hS
    omega

/-- A single charge on a vertex of the large component suffices. -/
theorem choose_charge (hv : 4 ≤ Fintype.card V) {d : ℕ} (gap : ShoreGap star d) :
    ∃ c : V → ZMod 2, (∑ v, c v) = 1 ∧ ¬Refutes ℚ (Tseitin star c) d := by
  obtain ⟨v,hv'⟩ := TS.choose_vertex star hv gap
  refine ⟨(fun u => if u = v then 1 else 0),by simp,?_⟩
  apply tseitin_lower star _ hv gap
  intro S hS he
  have hnot := hv' S ((visible_mem ..).mpr ⟨hS, by simp [he]⟩)
  simp [hnot]

end PCL
