import PCProof.PCBlockProduct
import PCProof.PCTransfer

/-!
# Restricting cube proofs through a threshold substitution

Each line gets its own signed projection. A projected summand depends
only on the blocks with at least b literals. We can expand it on those
blocks, since every nonzero value has a compatible physical witness.
-/
namespace PCAll.Block
open PCL Finset
open scoped Classical
variable {I Z : Type} [Fintype I] [DecidableEq I] {K : Type} [Field K]
    {R : (I → Bool) → Z → Prop} {D b : ℕ}

private theorem expand (H : Finset I) (f : (I → Bool) → K)
    (dep : ∀ z z', (∀ i ∈ H, z i = z' i) → f z = f z')
    (known : ∀ z, f z ≠ 0 → cube K H z ∈ derived K R D) :
    f ∈ derived K R D := by
  let fill (v : H → Bool) (i : I) := if h : i ∈ H then v ⟨i,h⟩ else false
  have e : f = ∑ v : H → Bool, f (fill v) • cube K H (fill v) := by
    funext z
    rw [sum_apply, sum_eq_single (fun i : H => z i)]
    · have h : ∀ i ∈ H, z i = fill (fun j : H => z j) i := by
        intro i hi
        simp [fill,hi]
      rw [Pi.smul_apply, smul_eq_mul, cube, if_pos h, mul_one]
      exact dep _ _ h
    · intro v _ hv
      have h : ¬∀ i ∈ H, z i = fill v i := by
        intro ha
        apply hv
        funext i
        simpa [fill,i.property] using (ha i i.property).symm
      rw [Pi.smul_apply, cube, if_neg h, smul_zero]
    · simp
  rw [e]
  apply Submodule.sum_mem
  intro v _
  by_cases h : f (fill v) = 0
  · simp [h]
  exact Submodule.smul_mem _ _ (known _ h)

omit [DecidableEq I] [Fintype I] in
private theorem replace {T : Finset I} {u v : I → Bool} (h : ∀ i ∈ T, u i = v i) :
    cube K T u = cube K T v := by
  funext z
  have he : (∀ i ∈ T, z i = u i) ↔ (∀ i ∈ T, z i = v i) :=
    ⟨fun a i hi => (a i hi).trans (h i hi),fun a i hi => (a i hi).trans (h i hi).symm⟩
  simp only [cube,he]

theorem lower (hb : 0 < b) {S : Finset (I × Fin (3*b))} {v : I × Fin (3*b) → Bool}
    (p : PC K (fun x => R (out b x)) D S v) :
    ∀ x, (∀ j ∈ S, x j = v j) → PC K R (D/b) (heavy b S) (out b x) := by
  induction p with
  | @start S v size valid =>
    intro x hx
    refine .start ((heavy_card hb S).trans (Nat.div_le_div_right size)) ?_
    obtain ⟨a,ha⟩ := valid
    obtain ⟨F,goal,H⟩ := project hb K S x
    have support := (H S x).2
    refine ⟨a,?_⟩
    intro z hz
    obtain ⟨w,hw,rfl⟩ := support z (by rw [goal,cube,if_pos hz]; exact one_ne_zero)
    exact ha w (fun i hi => (hw i hi).trans (hx i hi))
  | @step S v size L base small sub agree _ eqn ih =>
    intro x hx
    obtain ⟨F,goal,H⟩ := project hb K S x
    apply cube_of_mem ((heavy_card hb S).trans (Nat.div_le_div_right size))
    rw [←goal,replace hx]
    refine Submodule.span_induction
      (p := fun f _ => F f ∈ derived K R (D/b)) ?_ ?_ ?_ ?_ eqn
    · rintro _ ⟨p,hp,rfl⟩
      apply expand (heavy b p.1) _ (H p.1 p.2).1
      intro z hz
      obtain ⟨w,hw,rfl⟩ := (H p.1 p.2).2 z hz
      exact refine_mem (ih p hp w (fun i hi => (hw _ (sub p hp hi)).trans (agree p hp i hi)))
        (heavy_mono (sub p hp)) ((heavy_card hb p.1).trans (Nat.div_le_div_right (small p hp)))
    · simp
    · intro f g _ _ hf hg
      rw [map_add]
      exact Submodule.add_mem _ hf hg
    · intro a f _ hf
      rw [map_smul]
      exact Submodule.smul_mem _ a hf

end PCAll.Block
