import PCProof.PCCell
import PCProof.PCErase
import PCProof.PCChannel

/-!
# A product channel factoring the erasure graph

The middle word retains a bit with probability 1/8. Its marginal is
positive on the entire intermediate alphabet. The uncensored reference
product reconstructs the original edge measure exactly. Restricting the
two endpoints separately produces precisely the uncertified edge law.
-/

namespace PCAll.Markov
open Finset Channel
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev X (V : Type) := V → Bool
abbrev Y (V : Type) := Finset V × (V → Bool)
abbrev W (V : Type) := V → Option Bool

/-- Code the endpoint by its visibility flag and bit (dummy if erased). -/
def code : Y V ≃ (V → Bool × Bool) where
  toFun y i := (decide (i ∈ y.1),y.2 i)
  invFun z := (univ.filter fun i => (z i).1 = true, fun i => (z i).2)
  left_inv y := by
    apply Prod.ext
    · ext i; simp
    · rfl
  right_inv z := by
    funext i
    simp

def q (x : X V) (y : Y V) := ∏ i, Cell.forward (x i) (code y i)
def t (y : Y V) (x : X V) := ∏ i, Cell.reverse (code y i) (x i)
def K (x : X V) (y : Y V) (w : W V) := ∏ i, Cell.between (x i) (code y i) (w i)

def mid : Option Bool → ℝ
  | none => 7/8
  | some _ => 1/16

def m (w : W V) := ∏ i, mid (w i)

omit [DecidableEq V] in
theorem m_pos (w : W V) : 0 < m w := by
  apply prod_pos
  intro i _
  cases w i <;> norm_num [mid]

theorem m_law : Law (m (V := V)) := by
  refine ⟨fun w => (m_pos w).le, ?_⟩
  unfold m
  rw [← Fintype.prod_sum (fun _ : V => mid)]
  have he : ∑ w, mid w = 1 := by norm_num [Fintype.sum_option,Fintype.sum_bool,mid]
  simp [he]

private theorem prob_product (P : Finset V) (a b : ℝ) :
    ∏ i, (if i ∈ P then a else b) = a^P.card * b^(Fintype.card V - P.card) := by
  rw [←prod_mul_prod_compl P,prod_ite_of_true (fun i hi => hi),
    prod_ite_of_false (fun i hi => mem_compl.mp hi),prod_const,prod_const,card_compl]

private theorem q_value (x : X V) (y : Y V) (hc : ∀ i ∈ y.1, x i = y.2 i) :
    q x y = weight Erase.rate univ y.1 / 2^(Fintype.card V - y.1.card) := by
  have h (i : V) : Cell.forward (x i) (code y i) =
      if i ∈ y.1 then Erase.rate else (1-Erase.rate)/2 := by
    by_cases hi : i ∈ y.1
    · simp [code,Cell.forward,hi,hc i hi,Cell.p,Erase.rate]
    · simp [code,Cell.forward,hi,Cell.p,Erase.rate]
  unfold q
  simp_rw [h]
  rw [prob_product,div_pow,←mul_div_assoc,weight,card_univ]

private theorem t_value (x : X V) (y : Y V) (hc : ∀ i ∈ y.1, x i = y.2 i) :
    t y x = 1 / 2^(Fintype.card V - y.1.card) := by
  have h (i : V) : Cell.reverse (code y i) (x i) =
      if i ∈ y.1 then 1 else 1/2 := by
    by_cases hi : i ∈ y.1
    · simp [code,Cell.reverse,hi,hc i hi]
    · simp [code,Cell.reverse,hi]
  unfold t
  simp_rw [h]
  rw [prob_product,one_pow,one_mul,div_pow,one_pow]

omit [Fintype V] [DecidableEq V] in
private theorem transport {B : Set (X V)} {r : ℕ} {P : Finset V}
    {x y : X V} (h : Cert B P x r) (hc : ∀ i ∈ P, x i = y i) :
    Cert B P y r := by
  obtain ⟨T,ht,hk,he⟩ := h
  exact ⟨T,ht,hk,fun w hw => he w fun i hi => (hw i hi).trans (hc i (ht hi)).symm⟩

theorem support (B : Set (X V)) (r : ℕ) (x : X V) (y : Y V)
    (h : 0 < Erase.edge B r x y) :
    x ∈ B ∧ ¬ Cert B y.1 y.2 r ∧
    Erase.edge B r x y = Erase.left x * q x y ∧
    Erase.edge B r x y = Erase.right y * t y x := by
  unfold Erase.edge at h
  split_ifs at h with hb hc
  · refine ⟨hb.1, fun hy => hb.2 (transport hy (fun i hi => (hc i hi).symm)), ?_, ?_⟩
    · rw [Erase.edge,if_pos hb,if_pos hc,q_value x y hc,mul_div_assoc]
    · rw [Erase.edge,if_pos hb,if_pos hc,t_value x y hc,Erase.right,Erase.left,Erase.left]
      ring
  all_goals exact (lt_irrefl _ h).elim

theorem on_bad (B : Set (X V)) (r : ℕ) (x : X V) (y : Y V)
    (hx : x ∈ B) (hy : ¬Cert B y.1 y.2 r) :
    Erase.edge B r x y = Erase.right y * t y x := by
  by_cases hc : ∀ i ∈ y.1, x i = y.2 i
  · have hn : ¬ Cert B y.1 x r := fun h => hy (transport h hc)
    rw [Erase.edge,if_pos ⟨hx,hn⟩,if_pos hc,t_value x y hc,Erase.right,Erase.left,Erase.left]
    ring
  · have hz : t y x = 0 := by
      push Not at hc
      obtain ⟨i,hi,he⟩ := hc
      apply prod_eq_zero (mem_univ i)
      simp [code,Cell.reverse,hi,he]
    simp [Erase.edge,hc,hz]


private def A (x : Bool) (w : Option Bool) :=
  ∑ y, Cell.forward x y * Cell.between x y w

private def D (y : Bool × Bool) (w : Option Bool) :=
  ∑ x, Cell.reverse y x * Cell.between x y w

/-- The density ratio of the one-cell joint law to the product of its
marginals. For a recorded bit this is twice the agreement indicator, and
for an erased bit it is one. -/
private theorem cell_ref (x : Bool) (y : Bool × Bool) :
    ∑ w, A x w * D y w / mid w = 2 * Cell.reverse y x := by
  have hn (b : Bool) : (none : Option Bool) ≠ some b := by simp
  have hs (b : Bool) : some b ≠ (none : Option Bool) := by simp
  rcases y with ⟨e,b⟩
  cases x <;> cases e <;> cases b <;>
    norm_num [Fintype.sum_option, Fintype.sum_bool, Fintype.sum_prod_type,
      A, D, Cell.forward, Cell.reverse, Cell.between, Cell.h, Cell.p, Cell.q, mid, hn, hs]

private theorem push_left (x : X V) (w : W V) :
    push (K x) (q x) w = ∏ i, A (x i) (w i) := by
  unfold A
  rw [Fintype.prod_sum (fun i y => Cell.forward (x i) y * Cell.between (x i) y (w i)),
    ← code.sum_comp]
  simp only [prod_mul_distrib,push,q,K]

private theorem push_right (y : Y V) (w : W V) :
    push (fun x => K x y) (t y) w = ∏ i, D (code y i) (w i) := by
  unfold D
  rw [Fintype.prod_sum (fun i x => Cell.reverse (code y i) x * Cell.between x (code y i) (w i))]
  simp only [prod_mul_distrib,push,t,K]

theorem factor (x : X V) (y : Y V) :
    (∑ w, push (K x) (q x) w * push (fun x => K x y) (t y) w / m w) =
      2 ^ Fintype.card V * t y x := by
  have h := Fintype.prod_sum (fun i w => A (x i) w * D (code y i) w / mid w)
  simp_rw [fun i => cell_ref (x i) (code y i), prod_div_distrib,
    prod_mul_distrib, prod_const, card_univ] at h
  simp_rw [push_left,push_right,m,t]
  exact h.symm

theorem uncensored (x : X V) (y : Y V) :
    (∑ w, (Erase.left x * push (K x) (q x) w) *
      (Erase.right y * push (fun x => K x y) (t y) w) / m w) =
      Erase.right y * t y x := by
  have h (w : W V) : (Erase.left x * push (K x) (q x) w) *
      (Erase.right y * push (fun x => K x y) (t y) w) / m w =
      Erase.right y * Erase.left x *
        (push (K x) (q x) w * push (fun x => K x y) (t y) w / m w) := by ring
  simp_rw [h]
  have hn : Erase.left x * 2 ^ Fintype.card V = 1 := by
    simp only [Erase.left,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    exact one_div_mul_cancel (by positivity)
  rw [← mul_sum,factor,mul_assoc,← mul_assoc (Erase.left x),hn,one_mul]

/-- The product of reference measures at the intermediate word agrees
exactly with the edge mass after summing over the intermediate state. -/
theorem ref_eq (B : Set (X V)) (r : ℕ) (x : X V) (y : Y V) :
    (∑ w, (if x ∈ B then Erase.left x * push (K x) (q x) w else 0) *
      (if ¬Cert B y.1 y.2 r then
        Erase.right y * push (fun x => K x y) (t y) w else 0) / m w) =
      Erase.edge B r x y := by
  by_cases hb : x ∈ B
  · by_cases hD : ¬Cert B y.1 y.2 r
    · simp only [if_pos hb, if_pos hD]
      exact (uncensored x y).trans (on_bad B r x y hb hD).symm
    · have hz : Erase.edge B r x y = 0 :=
        le_antisymm (le_of_not_gt fun h => hD (support B r x y h).2.1)
          (Erase.edge_nonneg B r x y)
      simp only [if_neg hD,mul_zero,zero_div,sum_const_zero,hz]
  · simp [Erase.edge,hb]

theorem ref (B : Set (X V)) (r : ℕ) (x : X V) (y : Y V) :
    (∑ w, (if x ∈ B then Erase.left x * push (K x) (q x) w else 0) *
      (if ¬Cert B y.1 y.2 r then
        Erase.right y * push (fun x => K x y) (t y) w else 0) / m w) ≤
      Erase.edge B r x y :=
  (ref_eq B r x y).le

end
end PCAll.Markov
