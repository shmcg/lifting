import Lifting.Analytic.HCNecessary
import Lifting.Analytic.HCSufficient

/-!
# Sharp hypercontractivity threshold for positive recovery (Theorem 5.7)

For a finite gadget passing the graph criterion, the threshold for the
one-letter diagonal hypercontractive inequality is attained. Strictly above
it, the same base works both for a prefactor of one on all rectangles and
a uniform finite prefactor on all nonnegative products. Neither estimate
is possible at the threshold, even with a finite rectangle prefactor.
-/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive Filter Topology
open scoped Classical BigOperators
variable {γ p C : ℝ} {X Y : Type} [Fintype X] [Fintype Y]

variable {G : Gadget X Y}

lemma norm_cont (u : X → ℝ) (hp : 0 < p) : ContinuousAt (fun r : ℝ => normp r u) p := by
  simp only [normp,Fintype.expect_eq_sum_div_card]
  have h (x : X) : ContinuousAt (fun t : ℝ => |u x| ^ t) p :=
    continuousAt_const.rpow continuousAt_id (Or.inr hp)
  have hs (s : Finset X) : ContinuousAt (fun t : ℝ => ∑ x ∈ s, |u x| ^ t) p := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact continuousAt_const
    | @insert a s ha ih =>
      simp only [sum_insert ha]
      exact (h a).add ih
  exact ((hs univ).div_const _).rpow
    (continuousAt_const.div continuousAt_id hp.ne') (Or.inr (one_div_pos.mpr hp))

lemma hc_set_closed (G : Gadget X Y) :
    IsClosed {q : ℝ | 1 ≤ q ∧ q ≤ 2 ∧ HC G q} := by
  rw [isClosed_iff_frequently]
  intro x hx
  have hx' : x ∈ Set.Icc (1:ℝ) 2 :=
    isClosed_iff_frequently.mp isClosed_Icc x (hx.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hp := zero_lt_one.trans_le hx'.1
  refine ⟨hx'.1,hx'.2,?_⟩
  intro b u v hu hv
  by_contra! h
  have he := ((norm_cont u hp).mul (norm_cont v hp)).eventually_lt continuousAt_const h
  obtain ⟨t,ht,hh⟩ := (hx.and_eventually he).exists
  exact (ht.2.2 b u v hu hv).not_gt hh

lemma factors_indicators (h : Factors G γ p C) : Indicators G γ p C := by
  intro n u v hu hv
  exact h n u v (fun x => by rcases hu x with e|e <;> simp [e])
    (fun y => by rcases hv y with e|e <;> simp [e])

lemma positive_factors (h : PositiveRecovery G γ p) : Factors G γ p 1 := by
  intro n u v hu hv
  simpa using h n (fun x y => u x * v y) (fun _ : Unit => u) (fun _ => v)
    (fun _ => hu) (fun _ => hv) (fun x y => by simp)

lemma hc_lower (G : Gadget X Y) : BddBelow {q : ℝ | 1 ≤ q ∧ q ≤ 2 ∧ HC G q} :=
  ⟨1,fun _ h => h.1⟩

variable [Nonempty X] [Nonempty Y]

theorem threshold_least (hg : Combinatorial G) :
    IsLeast {q : ℝ | 1 ≤ q ∧ q ≤ 2 ∧ HC G q} (threshold G) := by
  obtain ⟨p,γ,hp,hp',hγ,H⟩ := (positive_iff G).mpr hg
  obtain ⟨q,hq,hqp,hc⟩ := necessary (factors_indicators (positive_factors H)) hγ hp.le zero_le_one
  exact (hc_set_closed G).isLeast_csInf ⟨q,hq.le,(hqp.trans hp').le,hc⟩ (hc_lower G)

theorem threshold_lt_of_indicators (h : Indicators G γ p C) (hγ : 1 < γ)
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hc : 0 ≤ C) : threshold G < p := by
  obtain ⟨q,hq,hqp,H⟩ := necessary h hγ hp hc
  exact (csInf_le (hc_lower G) (show q ∈ {q : ℝ | 1 ≤ q ∧ q ≤ 2 ∧ HC G q} from
    ⟨hq.le,(hqp.le.trans hp'),H⟩)).trans_lt hqp

/-- Theorem 5.7. The two equivalences have the identical strict endpoint. -/
theorem sharp_exponent (hg : Combinatorial G) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    (threshold G < p ↔ ∃ γ, 1 < γ ∧ Indicators G γ p 1) ∧
    (threshold G < p ↔ ∃ γ C, 1 < γ ∧ 0 < C ∧ Factors G γ p C) := by
  have hq := (threshold_least hg).1
  have H := sufficient hg hq.2.2 hq.1 (p := p)
  constructor
  · constructor
    · intro h
      obtain ⟨γ,_,a,_,b,_⟩ := H h
      exact ⟨γ,a,b⟩
    · rintro ⟨γ,a,b⟩
      exact threshold_lt_of_indicators b a hp hp' zero_le_one
  · constructor
    · intro h
      obtain ⟨γ,C,a,c,_,b⟩ := H h
      exact ⟨γ,C,a,c,b⟩
    · rintro ⟨γ,C,a,c,b⟩
      exact threshold_lt_of_indicators (factors_indicators b) a hp hp' c.le

end BaseLimit
