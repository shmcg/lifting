module

public import Lifting.FourBit.SoS.Recovery

/-!
# The degree convention on the sign cube

A Boolean word z encodes a sign word by mapping false to 1 and true to −1.
The roots permitted in the recovery theorem are exactly the linear span
of the squarefree sign monomials with fewer than d variables.
-/

@[expose] public section

noncomputable section
namespace SOSLift.Walsh
open Finset

variable {ι : Type} {d : ℕ}

def sign (b : Bool) : ℝ := if b then -1 else 1

def chi (s : Finset ι) (z : Word ι) : ℝ := ∏ i ∈ s, sign (z i)

def space (ι : Type) (d : ℕ) : Submodule ℝ (Word ι → ℝ) :=
  Submodule.span ℝ {f | ∃ s : Finset ι, s.card < d ∧ f = chi s}

def onSet (s : Finset ι) : Submodule ℝ (Word ι → ℝ) :=
  Submodule.span ℝ {f | ∃ t : Finset ι, t ⊆ s ∧ f = chi t}

lemma mono {s t : Finset ι} (hst : s ⊆ t) : onSet s ≤ onSet t := by
  apply Submodule.span_mono
  rintro _ ⟨r,hr,rfl⟩
  exact ⟨r,hr.trans hst,rfl⟩

lemma bounded {s : Finset ι} (hs : s.card < d) : onSet s ≤ space ι d := by
  apply Submodule.span_mono
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t,(card_le_card ht).trans_lt hs,rfl⟩

lemma adjoin [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    {f : Word ι → ℝ} (hf : f ∈ onSet s) :
    (fun z => sign (z i) * f z) ∈ onSet (insert i s) := by
  unfold onSet at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨t,ht,rfl⟩ := hg
    apply Submodule.subset_span
    refine ⟨insert i t, insert_subset_insert i ht, ?_⟩
    have hit : i ∉ t := fun h => hi (ht h)
    funext z
    simp [chi, hit]
  | zero => simp only [Pi.zero_apply, mul_zero]; exact (onSet (insert i s)).zero_mem
  | add x y _ _ hx hy =>
    simpa only [Pi.add_apply, mul_add] using!
      (onSet (insert i s)).add_mem hx hy
  | smul a g _ h =>
    have he : (fun z : Word ι => sign (z i) * (a • g) z) =
        a • fun z => sign (z i) * g z := by
      funext z
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    exact (onSet (insert i s)).smul_mem a h

/-- Expand an arbitrary function of a set of bits by successively splitting
the two restrictions into their average and their signed difference. -/
theorem expand (s : Finset ι) (f : Word ι → ℝ)
    (h : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y) :
    f ∈ onSet s := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hc : chi (∅ : Finset ι) ∈ onSet ∅ :=
      Submodule.subset_span (show ∃ t : Finset ι, t ⊆ ∅ ∧ chi ∅ = chi t from
        ⟨∅,Subset.rfl,rfl⟩)
    let c : Word ι := fun _ => false
    have he : f = f c • chi ∅ := by
      funext z
      simpa only [Pi.smul_apply, chi, Finset.prod_empty, smul_eq_mul, mul_one] using
        h z c (by simp)
    exact he.symm ▸ (onSet ∅).smul_mem (f c) hc
  | @insert i s hi ih =>
    let g := fun b (z : Word ι) => f (Function.update z i b)
    have hg (b : Bool) : g b ∈ onSet s := by
      apply ih
      intro x y hxy
      apply h
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp
      · have hji : j ≠ i := by rintro rfl; contradiction
        rw [Function.update_of_ne hji, Function.update_of_ne hji, hxy j hj]
    let u := (1/2 : ℝ) • (g false + g true)
    let v := (1/2 : ℝ) • (g false - g true)
    have hu : u ∈ onSet (insert i s) :=
      mono (subset_insert i s) ((onSet s).smul_mem _ ((onSet s).add_mem (hg _) (hg _)))
    have hv : v ∈ onSet s :=
      (onSet s).smul_mem _ ((onSet s).sub_mem (hg _) (hg _))
    have he : f = u + (fun z => sign (z i) * v z) := by
      funext z
      have hz : g (z i) z = f z := by simp [g]
      cases hb : z i <;> rw [hb] at hz <;>
        simp only [u,v,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sign,hb,hz] <;>
        norm_num <;> ring
    rw [he]
    exact (onSet (insert i s)).add_mem hu (adjoin hi hv)

/-- Equivalence with the standard multilinear degree convention. -/
theorem degreeLT_iff {f : Word ι → ℝ} : DegreeLT d f ↔ f ∈ space ι d := by
  constructor
  · intro hf
    induction hf with
    | zero => exact (space ι d).zero_mem
    | depends s hs f h => exact bounded hs (expand s f h)
    | add _ _ ih ik => exact (space ι d).add_mem ih ik
    | smul a _ ih => exact (space ι d).smul_mem a ih
  · intro hf
    unfold space at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨s,hs,rfl⟩ := hg
      apply DegreeLT.depends s hs
      intro x y h
      exact Finset.prod_congr rfl fun i hi => congrArg sign (h i hi)
    | zero => exact .zero
    | add _ _ _ _ hx hy => exact .add hx hy
    | smul a _ _ hx => exact .smul a hx

/-- The cone used in recovery consists exactly of finite sums of squares of
elements of the low-degree Walsh span. In particular the scale constructor
does not enlarge the standard SOS cone. -/
theorem sos_iff {f : Word ι → ℝ} :
    SOS d f ↔ ∃ (J : Type) (_ : Fintype J) (g : J → Word ι → ℝ),
      (∀ j, g j ∈ space ι d) ∧ f = fun z => ∑ j, (g j z)^2 := by
  constructor
  · intro hf
    induction hf with
    | zero =>
      refine ⟨Empty, inferInstance, fun _ _ => 0, ?_, ?_⟩
      · intro j; cases j
      · funext z; simp
    | @square g hg =>
      refine ⟨Unit, inferInstance, fun _ => g, fun _ => degreeLT_iff.mp hg, ?_⟩
      funext z
      simp
    | add _ _ ih ik =>
      obtain ⟨J,t,g,hg,rfl⟩ := ih
      obtain ⟨K,u,h,hh,rfl⟩ := ik
      refine ⟨J ⊕ K, inferInstance, Sum.elim g h, ?_, ?_⟩
      · rintro (j|k)
        · exact hg j
        · exact hh k
      · funext z
        rw [Fintype.sum_sum_type]
        rfl
    | @scale g a ha _ ih =>
      obtain ⟨J,t,h,hh,rfl⟩ := ih
      refine ⟨J,t,fun j => Real.sqrt a • h j,fun j => (space ι d).smul_mem _ (hh j),?_⟩
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt ha, Finset.mul_sum]
  · rintro ⟨J,t,g,hg,rfl⟩
    exact SOS.sum (f:=fun j z => (g j z)^2) univ
      (fun j => SOS.square (degreeLT_iff.mpr (hg j)))

end SOSLift.Walsh
