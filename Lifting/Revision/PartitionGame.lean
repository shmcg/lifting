import Lifting.Balanced.Signed
import Mathlib.Data.Fintype.EquivFin

/-! The small output game for Proposition 7.11. Index the three chains in
reverse order, so each nonempty prfx has twice the previous mass. -/
noncomputable section
namespace PartitionGap
open Finset Balanced
abbrev GroupId := Fin 3
abbrev Label (l : ℕ) := Option (Fin (l+1) × GroupId)
abbrev Row (l : ℕ) := Fin (l+2) × GroupId
abbrev Answer (l : ℕ) := Bool × Label l
variable {l : ℕ}

def hit (i : ℕ) (a : GroupId) : Label l → ℝ
  | none => if i = 1 then 1 else 0
  | some (j,b) => if b = a then (if j.val < i then 0 else 1)
                   else (if j.val + 1 < i then 1 else 0)

def loss (t : Bool) (r : Row l) (u : Answer l) : ℝ :=
  if u.1 = t then 0 else 1 - hit r.1.val r.2 u.2

lemma hit_range (i : ℕ) (a : GroupId) (j : Label l) :
    hit i a j = 0 ∨ hit i a j = 1 := by
  cases j with
  | none => simp [hit]; exact or_comm.mp (em _)
  | some x => rcases x with ⟨x,b⟩; simp only [hit]; split_ifs <;> simp

lemma loss_range (t : Bool) (r : Row l) (u : Answer l) :
    loss t r u = 0 ∨ loss t r u = 1 := by
  unfold loss
  rcases hit_range r.1.val r.2 u.2 with h | h <;> split <;> simp [h]

lemma total (t : Bool) (r : Row l) : ∃ u, loss t r u = 0 :=
  ⟨(t,none), by simp [loss]⟩

def m (l : ℕ) : ℝ := 3 * 2^l + 1
def err (l : ℕ) : ℝ := (2 * 2^l + 1) / m l
lemma m_pos (l : ℕ) : 0 < m l := by unfold m; positivity
lemma err_pos (l : ℕ) : 0 < err l := div_pos (by positivity) (m_pos _)
lemma err_gap (l : ℕ) : err l / 2 = 1/3 + 1/(6*m l) := by
  have := m_pos l
  unfold err
  field_simp
  unfold m
  ring

def c (j : ℕ) : ℝ := if j = 0 then 1 else 2^(j-1)
def price : Label l → ℝ
  | none => 1
  | some (j,_) => c j.val

def prfx (i : ℕ) : ℝ := if i = 0 then 0 else 2^(i-1)
lemma prfx_succ (i : ℕ) : prfx (i+1) = prfx i + c i := by
  cases i with
  | zero => norm_num [prfx,c]
  | succ i => simp [prfx,c,pow_succ]; ring

lemma sum_c (k : ℕ) : ∑ j ∈ range k, c j = prfx k := by
  induction k with
  | zero => simp [prfx]
  | succ k ih => rw [sum_range_succ,ih,prfx_succ]

lemma prfx_cut (l i : ℕ) (hi : i ≤ l+1) :
    (∑ j : Fin (l+1), if j.val < i then c j.val else 0) = prfx i := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i then c j else 0), ← sum_filter,
    show ((range (l+1)).filter fun j => j < i) = range i by
      ext j; simp only [mem_filter,mem_range]; omega]
  exact sum_c i

lemma price_sum (l : ℕ) : (∑ j : Label l, price j) = m l := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [price, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    ← mul_sum, Fin.sum_univ_eq_sum_range c, sum_c]
  simp [prfx,m]; ring

lemma price_hit_row (a : GroupId) (i : ℕ) (j : Fin (l+1)) :
    (∑ b : GroupId, price (some (j,b)) * hit i a (some (j,b))) =
      c j.val - (if j.val < i then c j.val else 0)
        + 2 * (if j.val < i-1 then c j.val else 0) := by
  have aux (x y : ℝ) : (∑ b : GroupId, if b = a then x else y) = x + 2*y := by
    simp_rw [show ∀ b : GroupId, (if b = a then x else y) = y + (if b = a then x-y else 0)
      from fun b => by split <;> ring]
    simp [sum_add_distrib]; ring
  simp only [price, hit, ← mul_sum, aux]
  split_ifs <;> first | omega | ring

lemma price_hit (r : Row l) :
    (∑ j : Label l, price j * hit r.1.val r.2 j) = 2^l := by
  obtain ⟨⟨i,hi⟩,a⟩ := r
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [price_hit_row, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    prfx_cut l i (by omega), prfx_cut l (i-1) (by omega), Fin.sum_univ_eq_sum_range c, sum_c]
  cases i with
  | zero => simp [price,hit,prfx]
  | succ i => cases i with
    | zero => simp [price,hit,prfx]
    | succ i => simp [price,hit,prfx,pow_succ]; ring

def dist (j : Label l) : ℝ := price j / m l

lemma dist_nn (j : Label l) : 0 ≤ dist j := by
  refine div_nonneg ?_ (m_pos _).le
  cases j with
  | none => simp [price]
  | some x => rcases x with ⟨x,b⟩; simp only [price,c]; split <;> positivity

lemma dist_sum (l : ℕ) : (∑ j : Label l, dist j) = 1 := by
  simp only [dist, div_eq_mul_inv, ← sum_mul, price_sum, mul_inv_cancel₀ (m_pos l).ne']

lemma dist_loss (r : Row l) (t t' : Bool) :
    (∑ j : Label l, dist j * loss t r (t',j)) = if t' = t then 0 else err l := by
  by_cases ht : t' = t
  · simp [loss, ht]
  simp only [loss,ht,ite_false,dist, div_mul_eq_mul_div, mul_sub, mul_one]
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, price_sum, price_hit, err]
  unfold m
  ring

abbrev Dual (l : ℕ) := Option (Fin (l+1)) × GroupId

def rowOf (d : Dual l) : Row l := (match d.1 with
  | none => 0
  | some k => ⟨l+1-k.val,by omega⟩, d.2)

def dprice (d : Dual l) : ℝ := match d.1 with
  | none => 2^l + 2
  | some k => 2^k.val

lemma sum_pow (n : ℕ) : ∑ i ∈ range n, (2:ℝ)^i = 2^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring

lemma pow_cut (l i : ℕ) (hi : i ≤ l+1) :
    (∑ j : Fin (l+1), if j.val < i then (2:ℝ)^j.val else 0) = 2^i - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i then (2:ℝ)^j else 0), ← sum_filter,
    show ((range (l+1)).filter fun j => j < i) = range i by
      ext j; simp only [mem_filter,mem_range]; omega]
  exact sum_pow i

lemma dprice_sum (l : ℕ) : (∑ d : Dual l, dprice d) = 3 * m l := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [dprice, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)^i), sum_pow]
  simp [m,pow_succ]; ring

lemma dprice_pos (d : Dual l) : 0 < dprice d := by
  rcases d with ⟨_|k,a⟩ <;> simp only [dprice] <;> positivity

lemma dprice_hit_row (k j : Fin (l+1)) (b : GroupId) :
    (∑ a, dprice (some k,a) * hit (rowOf (some k,a)).1.val a (some (j,b))) =
    2^k.val - (if k.val < l - j.val + 1 then 2^k.val else 0)
       + 2 * (if k.val < l - j.val then 2^k.val else 0) := by
  have aux (x y : ℝ) : (∑ a : GroupId, if b = a then x else y) = x + 2*y := by
    simp_rw [show ∀ a : GroupId, (if b = a then x else y) = y + (if b = a then x-y else 0)
      from fun a => by split <;> ring]
    simp [sum_add_distrib]; ring
  simp only [dprice,rowOf,hit, ← mul_sum]
  change 2^k.val * (∑ a : GroupId, if b = a then (if j.val < l+1-k.val then (0:ℝ) else 1) else (if j.val+1 < l+1-k.val then 1 else 0)) = _
  rw [aux]
  split_ifs <;> first | omega | ring

lemma dprice_hit (j : Label l) :
    (∑ d : Dual l, dprice d * hit (rowOf d).1.val (rowOf d).2 j) = 3 * 2^l := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  cases j with
  | none =>
    have aux (k : Fin (l+1)) : l + 1 - k.val = 1 ↔ k = Fin.last l := by
      rw [Fin.ext_iff, Fin.val_last]; omega
    simp [rowOf,dprice,hit,aux,mul_ite]
  | some x =>
    rcases x with ⟨j,b⟩
    have hc : (∑ a, dprice ((none,a) : Dual l) * hit (rowOf ((none,a) : Dual l)).1.val
                   (rowOf ((none,a) : Dual l)).2 (some (j,b))) = 2^l + 2 := by
      simp [rowOf,dprice,hit,mul_ite]
    rw [hc]
    change _ + (∑ k : Fin (l+1), ∑ a, dprice (some k,a) * hit (rowOf (some k,a)).1.val a
      (some (j,b))) = _
    simp only [dprice_hit_row, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      pow_cut l (l-j.val) (by omega), pow_cut l (l-j.val+1) (by omega),
      Fin.sum_univ_eq_sum_range (fun i => (2:ℝ)^i), sum_pow, pow_succ]
    ring

lemma dual_loss (u : Answer l) :
    (∑ b : Bool × Dual l, dprice b.2 * loss b.1 (rowOf b.2) u) =
      3 * m l * err l := by
  have fixed : (∑ d : Dual l, dprice d * (1 - hit (rowOf d).1.val (rowOf d).2 u.2)) =
      3 * m l * err l := by
    simp only [mul_sub,mul_one,sum_sub_distrib,dprice_sum,dprice_hit]
    have := m_pos l
    unfold err
    field_simp
    unfold m; ring
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  cases h : u.1 <;> simp [loss,h,fixed]

lemma bad {ι : Type} [Fintype ι] (w : ι → ℝ) (out : ι → Answer l) :
    ∃ t r, (err l / 2) * ∑ i, w i ≤ ∑ i, w i * loss t r (out i) := by
  by_contra! h
  have less := sum_lt_sum_of_nonempty (univ_nonempty (α := Bool × Dual l))
    (fun b _ => mul_lt_mul_of_pos_left (h b.1 (rowOf b.2)) (dprice_pos b.2))
  have he (b : Bool × Dual l) : dprice b.2 * (∑ i, w i * loss b.1 (rowOf b.2) (out i)) =
      ∑ i, w i * (dprice b.2 * loss b.1 (rowOf b.2) (out i)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  have hh : (∑ b : Bool × Dual l, dprice b.2) = 2 * (3 * m l) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool,dprice_sum]; ring
  simp only [he, ← sum_mul,hh] at less
  rw [sum_comm] at less
  simp only [← mul_sum, dual_loss, ← sum_mul] at less
  linarith

end PartitionGap
