import Lifting.Revision.PartitionComm

/-! # Both directions of the partition bound separation

Use losses in {0,1}, with loss zero denoting validity. LP values are the
infima over arbitrary finite weighted families. Costs are charged before
averaging: weight times 2^width for queries, weight alone for rectangles.
The conclusion gives exponential inequalities for the LP values themselves.
-/
noncomputable section
namespace PartitionGap
open Finset Balanced SelectorPower
open scoped BigOperators

variable {n d l r k : ℕ}

def Total (R : Word n → Answer l → ℝ) : Prop :=
  (∀ z a, R z a = 0 ∨ R z a = 1) ∧ ∀ z, ∃ a, R z a = 0

lemma total_rel (C : Code n d r) (p : Vec r → Row l) : Total (C.rel p) :=
  ⟨fun _ _ => loss_range _ _ _, fun _ => total _ _⟩

def queryCosts (R : Word n → Answer l → ℝ) (e : ℝ) : Set ℝ :=
  {c | ∃ (ι : Type) (_ : Fintype ι) (Q : Query R e ι), Q.cost = c}

def commCosts (hk : 0 < k) (R : Word n → Answer l → ℝ) (e : ℝ) : Set ℝ :=
  {c | ∃ (ι : Type) (_ : Fintype ι) (P : Comm hk R e ι), P.cost = c}

def queryBound (R : Word n → Answer l → ℝ) (e : ℝ) : ℝ := sInf (queryCosts R e)
def commBound (hk : 0 < k) (R : Word n → Answer l → ℝ) (e : ℝ) : ℝ :=
  sInf (commCosts hk R e)

variable {R : Word n → Answer l → ℝ} {e : ℝ}

lemma bounded_query : BddBelow (queryCosts R e) := by
  refine ⟨0,?_⟩
  rintro c ⟨ι,h,Q,rfl⟩
  exact sum_nonneg fun i _ => mul_nonneg (Q.nn i) (by positivity)

lemma bounded_comm (hk : 0 < k) : BddBelow (commCosts hk R e) := by
  refine ⟨0,?_⟩
  rintro c ⟨ι,h,P,rfl⟩
  exact sum_nonneg fun i _ => P.nn i

lemma box_all (x y : Word n) : box univ x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [box,h]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ i) (ite_eq_right (Ne.symm hi))

lemma feasible_query (hR : Total R) (he : 0 ≤ e) : (queryCosts R e).Nonempty := by
  choose a ha using hR.2
  have hq : Nonempty (Query R e (Word n)) := by
    refine ⟨⟨fun _ => 1,fun _ => univ,id,a,fun _ => zero_le_one,?_,?_⟩⟩
    · intro x; simp [box_all]
    · intro x; simpa [box_all,ite_mul,ha] using he
  obtain ⟨Q⟩ := hq
  exact ⟨Q.cost,_,inferInstance,Q,rfl⟩

lemma feasible_comm (hk : 0 < k) (hR : Total R) (he : 0 ≤ e) :
    (commCosts hk R e).Nonempty := by
  choose a ha using hR.2
  let b := fun z : Input n k × Input n k => a (out hk z.1 z.2)
  let u := fun (z : Input n k × Input n k) x => if z.1 = x then (1:ℝ) else 0
  let v := fun (z : Input n k × Input n k) y => if z.2 = y then (1:ℝ) else 0
  have ind (z : Input n k × Input n k) (x y) :
      u z x * v z y = if z = (x,y) then 1 else 0 := by
    simp only [u,v,Prod.ext_iff]; split_ifs <;> simp_all
  have hp : Nonempty (Comm hk R e (Input n k × Input n k)) := by
    refine ⟨⟨fun _ => 1,u,v,b,fun _ => zero_le_one,?_,?_,?_,?_⟩⟩
    · intro i x; unfold u; split <;> simp
    · intro i y; unfold v; split <;> simp
    · intro x y; simp only [one_mul,ind,Fintype.sum_ite_eq']
    · intro x y
      simp only [one_mul,ind,ite_mul,zero_mul,Fintype.sum_ite_eq',b,ha]
      exact he
  obtain ⟨P⟩ := hp
  exact ⟨P.cost,_,inferInstance,P,rfl⟩

lemma answer_count (hd : 4 ≤ d) (hl : l ≤ 2*d) :
    Fintype.card (Answer l) ≤ 2 * (9*d) := by
  simp [Answer, Label, GroupId]
  omega

/-- Both directions use the same d and δ. For each fixed k≥5 the
reverse separation already holds on the same second relation. -/
theorem at_length (hd : 4 ≤ d) (hr : 2^r = 8*d) :
    ∃ (R : Word (9*d) → Answer d → ℝ) (S : Word (9*d) → Answer (2*d) → ℝ),
      Total R ∧ Total S ∧
      Fintype.card (Answer d) ≤ 2 * (9*d) ∧ Fintype.card (Answer (2*d)) ≤ 2 * (9*d) ∧
      commBound (show 0 < 1 by decide) R (1/3) ≤ 4 ∧
      (2:ℝ)^d / 48 ≤ queryBound R (1/3 + δ d) ∧
      queryBound S (1/3) < 2 ∧
      ∀ k : ℕ, ∀ hk : 5 ≤ k,
        (5/4:ℝ)^d / 48 ≤ commBound (show 0 < k by omega) S (1/3 + δ d) := by
  obtain ⟨C⟩ := code_exists hd hr
  obtain ⟨p,hp⟩ := row_surj (show d ≤ 2*d by omega) hd hr
  obtain ⟨q,hq⟩ := row_surj (show 2*d ≤ 2*d by omega) hd hr
  refine ⟨C.rel p,C.rel q,total_rel C p,total_rel C q,answer_count hd (by omega),
    answer_count hd le_rfl,?_,?_,?_,?_⟩
  · obtain ⟨ι,h,P,hP⟩ := comm_upper C p
    exact (csInf_le (bounded_comm _) ⟨ι,h,P,rfl⟩).trans hP
  · apply le_csInf (feasible_query (total_rel C p) (by unfold δ; positivity))
    rintro c ⟨ι,h,Q,rfl⟩
    exact query_lower C (by omega) p hp Q
  · obtain ⟨Q,hQ⟩ := query_upper C q
    exact lt_of_le_of_lt (csInf_le bounded_query ⟨_,inferInstance,Q,rfl⟩) hQ
  · intro k hk
    apply le_csInf (feasible_comm _ (total_rel C q) (by unfold δ; positivity))
    rintro c ⟨ι,h,P,rfl⟩
    exact comm_lower C (by omega) hk q hq P

/-- Proposition 7.11. There are arbitrarily large n=9d with both
separations at the common additional error δ = 1/(48·4^d). -/
theorem separations (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧ 4 ≤ d ∧
    ∃ (R : Word (9*d) → Answer d → ℝ) (S : Word (9*d) → Answer (2*d) → ℝ),
      Total R ∧ Total S ∧
      Fintype.card (Answer d) ≤ 2 * (9*d) ∧ Fintype.card (Answer (2*d)) ≤ 2 * (9*d) ∧
      commBound (show 0 < 1 by decide) R (1/3) ≤ 4 ∧
      (2:ℝ)^d / 48 ≤ queryBound R (1/3 + δ d) ∧
      queryBound S (1/3) < 2 ∧
      ∀ k : ℕ, ∀ hk : 5 ≤ k,
        (5/4:ℝ)^d / 48 ≤ commBound (show 0 < k by omega) S (1/3 + δ d) := by
  have hd : N+4 < 2^(N+4) := Nat.lt_two_pow_self
  refine ⟨2^(N+4),by omega,by omega,at_length (r := 3 + (N+4)) (by omega) ?_⟩
  rw [pow_add]; norm_num

end PartitionGap
