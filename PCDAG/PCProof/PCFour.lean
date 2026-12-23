import PCProof.PCCell
import PCProof.PCChannel
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Single-cell contraction via four copies

Couple four uses of the channel so the output coordinates are
independent under the reference law. Data processing bounds their joint
divergence, while the difference between this divergence and the sum
of the four marginal divergences is nonnegative by log-sum.
-/

namespace PCAll.Cell
open Channel Removal Finset Real
open scoped Classical
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {u v : X → ℝ} {k : X → Y → ℝ}

private theorem pushLaw (hu : Law u) (hk : ∀ x, Law (k x)) : Law (push k u) where
  nn _ := sum_nonneg (fun x _ => mul_nonneg (hu.nn x) ((hk x).nn _))
  total := by
    unfold push
    rw [sum_comm]
    simp_rw [← mul_sum,fun x => (hk x).total,mul_one]
    exact hu.total

private theorem finitePos {f : X → ℝ} (hf : 0 < ∑ x, f x) : ∃ x, 0 < f x := by
  by_contra! he
  exact hf.not_ge (sum_nonpos fun x _ => he x)

private theorem pushSupport (hu : Law u) (hv : Law v) (hk : ∀ x, Law (k x))
    (hs : ∀ x, 0 < u x → 0 < v x) (y : Y) (hy : 0 < push k u y) :
    0 < push k v y := by
  obtain ⟨x,hx⟩ := finitePos (f := fun x => u x * k x y) hy
  have hn := (hk x).nn y
  have hp := (pos_of_mul_pos_left hx hn)
  have hq := (pos_of_mul_pos_right hx (hu.nn x))
  exact (mul_pos (hs x hp) hq).trans_le (single_le_sum
    (f := fun x => v x * k x y) (fun x _ => mul_nonneg (hv.nn x) ((hk x).nn _)) (mem_univ x))

private theorem scaled (a b : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    term (a*c) (b*c) = c * term a b := by
  rcases hc.eq_or_lt with h|h
  · simp [← h,term]
  unfold term
  rw [mul_div_mul_right _ _ h.ne']
  ring

private theorem process (hu : Law u) (hv : Law v) (hk : ∀ x, Law (k x))
    (hs : ∀ x, 0 < u x → 0 < v x) :
    kl (push k u) (push k v) ≤ kl u v := by
  calc
    _ ≤ ∑ y, ∑ x, term (u x * k x y) (v x * k x y) := by
      apply sum_le_sum
      intro y _
      apply log_sum _ _ (fun x => mul_nonneg (hu.nn x) ((hk x).nn y))
        (fun x => mul_nonneg (hv.nn x) ((hk x).nn y)) _ le_rfl
      intro x hx
      exact mul_pos (hs x (pos_of_mul_pos_left hx ((hk x).nn _)))
        (pos_of_mul_pos_right hx (hu.nn x))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      simp_rw [fun y => scaled (u x) (v x) ((hk x).nn y),← sum_mul,(hk x).total,one_mul]

abbrev Four (Y : Type) := Fin 4 → Y

def prodLaw (a : Y → ℝ) (z : Four Y) : ℝ := ∏ i, a (z i)

private theorem prod_total {a : Y → ℝ} (ha : Law a) : ∑ z, prodLaw a z = 1 := by
  have h := Fintype.prod_sum (κ := fun _ : Fin 4 => Y) (fun _ => a)
  unfold prodLaw
  rw [← h]
  simp [ha.total]

private theorem prod_marginal {a : Y → ℝ} (ha : Law a) (i : Fin 4) (f : Y → ℝ) :
    ∑ z, prodLaw a z * f (z i) = ∑ y, a y * f y := by
  let g := fun (j : Fin 4) (y : Y) => a y * if i = j then f y else 1
  calc
    _ = ∑ z : Four Y, ∏ j, g j (z j) := by
      apply sum_congr rfl
      intro z _
      unfold g prodLaw
      rw [prod_mul_distrib,Fintype.prod_ite_eq i (fun j => f (z j))]
    _ = ∏ j, ∑ y, g j y := (Fintype.prod_sum (κ := fun _ : Fin 4 => Y) g).symm
    _ = _ := by
      have h (j : Fin 4) : ∑ y, g j y = if i = j then ∑ y, a y * f y else 1 := by
        by_cases he : i = j <;> simp [g,he,ha.total]
      simp_rw [h]
      exact Fintype.prod_ite_eq i (fun _ => ∑ y, a y * f y)

/-- Same marginal at all four positions, tested against all real functions. -/
def Marginal (a : Y → ℝ) (b : Four Y → ℝ) : Prop :=
  ∀ i : Fin 4, ∀ f : Y → ℝ, ∑ z, b z * f (z i) = ∑ y, a y * f y

private theorem subadd {a b : Y → ℝ} {m : Four Y → ℝ}
    (ha : Law a) (hm : Law m) (h : Marginal a m)
    (hs : ∀ z, 0 < m z → 0 < prodLaw b z) :
    4 * kl a b ≤ kl m (prodLaw b) := by
  have support (z) (hz : 0 < m z) (i : Fin 4) : 0 < a (z i) := by
    let f := fun y => if z i = y then (1:ℝ) else 0
    have he := h i f
    have eq : ∑ y, a y * f y = a (z i) := by simp [f]
    rw [eq] at he
    rw [← he]
    apply lt_of_lt_of_le _ (single_le_sum (f := fun w => m w * f (w i))
      (fun w _ => mul_nonneg (hm.nn _) (by unfold f; split <;> norm_num)) (mem_univ z))
    simpa [f] using hz
  have prodPos (z) (hz : 0 < m z) : 0 < prodLaw a z :=
    prod_pos fun i _ => support z hz i
  have hkl : 0 ≤ kl m (prodLaw a) := by
    have he := log_sum m (prodLaw a) hm.nn
      (fun z => prod_nonneg (fun j _ => ha.nn (z j))) prodPos (prod_total ha).le
    rw [hm.total,term,div_one,log_one,mul_zero] at he
    exact he
  let f := fun y => log (a y / b y)
  have splitTerm (z) : term (m z) (prodLaw b z) =
      term (m z) (prodLaw a z) + ∑ i, m z * f (z i) := by
    rcases (hm.nn z).eq_or_lt with hz|hz
    · simp [←hz,term]
    have hp := prodPos z hz
    have hq := hs z hz
    have hn : ∀ i ∈ univ, a (z i) / b (z i) ≠ 0 := by
      apply (Finset.prod_ne_zero_iff).mp
      rw [prod_div_distrib]
      exact div_ne_zero hp.ne' hq.ne'
    unfold term f
    rw [← mul_sum,← Real.log_prod _ _ hn,prod_div_distrib]
    change _ = _ + m z * log (prodLaw a z / prodLaw b z)
    rw [log_div hz.ne' hq.ne',log_div hz.ne' hp.ne',log_div hp.ne' hq.ne']
    ring
  unfold kl
  simp_rw [splitTerm,sum_add_distrib]
  rw [sum_comm (s := univ) (t := (univ : Finset (Fin 4)))]
  simp_rw [fun i => h i f]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  change 4 * kl a b ≤ kl m (prodLaw a) + 4 * kl a b
  exact le_add_of_nonneg_left hkl

/-- A four-output coupling with independent reference outputs contracts
relative entropy by at least a factor of four. -/
theorem contract_four (hv : Law v) (hk : ∀ x, Law (k x))
    (J : X → Four Y → ℝ) (hJ : ∀ x, Law (J x))
    (marginal : ∀ x, Marginal (k x) (J x))
    (product : push J v = prodLaw (push k v)) : Contract v k where
  ref := hv
  kernel := hk
  bound := by
    intro r hr hs
    have m : Marginal (push k r) (push J r) := by
      intro i f
      unfold push
      simp_rw [sum_mul]
      rw [sum_comm,sum_comm (s := (univ : Finset Y))]
      apply sum_congr rfl
      intro x _
      simp_rw [mul_assoc,← mul_sum]
      rw [marginal x i f]
    have supp := pushSupport hr hv hJ hs
    have dp := process hr hv hJ hs
    rw [product] at dp supp
    exact (subadd (pushLaw hr hk) (pushLaw hr hJ) m supp).trans dp

theorem forwardLaw (x : Bool) : Law (forward x) where
  nn := by
    rintro ⟨b,c⟩
    cases b <;> cases c <;> cases x <;> norm_num [forward,p]
  total := by
    cases x <;> norm_num [Fintype.sum_prod_type,Fintype.sum_bool,forward,p]

theorem reverseLaw (y : Bool × Bool) : Law (reverse y) where
  nn := by
    intro x
    rcases y with ⟨b,c⟩
    cases b <;> cases c <;> cases x <;> norm_num [reverse]
  total := by
    rcases y with ⟨b,c⟩
    cases b <;> cases c <;> norm_num [Fintype.sum_bool,reverse]

theorem betweenLaw (x : Bool) (y : Bool × Bool) : Law (between x y) where
  nn := by
    intro w
    unfold between
    split_ifs <;> norm_num [h,p,q]
  total := by
    rcases y with ⟨b,c⟩
    cases x <;> cases b <;> simp [Fintype.sum_option,between]

/-- Single-coordinate output law for a fixed full input bit. -/
def mid (x : Bool) (w : Option Bool) : ℝ :=
  if w = some x then q else if w = none then 1-q else 0

theorem forward_mid (x : Bool) : push (between x) (forward x) = mid x := by
  funext w
  cases w with
  | none => cases x <;> simp [push,Fintype.sum_prod_type,between,forward,h,p,q,mid] <;> norm_num
  | some y =>
    cases y <;> cases x <;> norm_num [push,Fintype.sum_prod_type,Fintype.sum_bool,between,forward,h,p,q,mid]

theorem midLaw (x : Bool) : Law (mid x) := by
  rw [← forward_mid]
  exact pushLaw (forwardLaw x) (betweenLaw x)

private def atom (x : Bool) (z : Four (Option Bool)) : ℝ :=
  if (fun _ => some x) = z then 1 else 0

/-- Condition four independent reveals of probability 1/8 on whether
all four positions reveal the bit. This event has mass 1/4096. -/
def fourReveal (x : Bool) (y : Bool × Bool) (z : Four (Option Bool)) : ℝ :=
  if y.1 then atom x z else (prodLaw (mid x) z - p * atom x z) / (1-p)

private theorem reveal_nn (x : Bool) (y : Bool × Bool) (z : Four (Option Bool)) :
    0 ≤ fourReveal x y z := by
  unfold fourReveal
  split
  · unfold atom
    split <;> norm_num
  · apply div_nonneg _ (by norm_num [p])
    unfold atom
    split
    next hz =>
      subst z
      norm_num [prodLaw,mid,q,p]
    next =>
      rw [mul_zero,sub_zero]
      exact prod_nonneg (fun i _ => (midLaw x).nn (z i))

private theorem mid_test (x : Bool) (f : Option Bool → ℝ) :
    ∑ w, mid x w * f w = q * f (some x) + (1-q) * f none := by
  cases x <;> simp [Fintype.sum_option,mid,add_comm]

private theorem reveal_marginal (x : Bool) (y : Bool × Bool) :
    Marginal (between x y) (fourReveal x y) := by
  intro i f
  have ea : ∑ z, atom x z * f (z i) = f (some x) := by simp [atom]
  by_cases hy : y.1 = true
  · simp only [fourReveal,hy,if_true,ea]
    cases x <;> simp [between,hy]
  · simp only [fourReveal,if_neg hy,div_mul_eq_mul_div,sub_mul,mul_assoc,
      ← sum_div,sum_sub_distrib,← mul_sum,ea,prod_marginal (midLaw x),mid_test]
    cases x <;> simp [between,hy,Fintype.sum_option,h,p,q] <;> ring

private theorem reveal_law (x : Bool) (y : Bool × Bool) : Law (fourReveal x y) where
  nn := reveal_nn x y
  total := by
    simpa [(betweenLaw x y).total] using reveal_marginal x y 0 (fun _ => (1:ℝ))

private theorem reveal_product (x : Bool) :
    push (fourReveal x) (forward x) = prodLaw (push (between x) (forward x)) := by
  rw [forward_mid]
  funext z
  cases x <;> norm_num [push,Fintype.sum_prod_type,Fintype.sum_bool,forward,fourReveal,p] <;> ring

/-- The erasure flag is the AND of four independent reveals. -/
theorem contract_forward (x : Bool) : Contract (forward x) (between x) :=
  contract_four (forwardLaw x) (betweenLaw x) (fourReveal x) (reveal_law x)
    (reveal_marginal x) (reveal_product x)

private theorem kl_self (a : X → ℝ) : kl a a = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : a i = 0
  · simp [term,hi]
  · simp [term,div_self hi]

private theorem erased_none (b : Bool) {a : Bool → ℝ} (ha : Law a) :
    push (fun x => between x (false,b)) a none = 1-h := by
  have hs (x : Bool) : between x (false,b) none = 1-h := by simp [between]
  unfold push
  simp_rw [hs,← sum_mul,ha.total,one_mul]

private theorem erased_some (b : Bool) (a : Bool → ℝ) (z : Bool) :
    push (fun x => between x (false,b)) a (some z) = a z * h := by
  cases z <;> simp [push,between]

private theorem erase_kl (b : Bool) {a c : Bool → ℝ} (ha : Law a) (hc : Law c) :
    kl (push (fun x => between x (false,b)) a)
      (push (fun x => between x (false,b)) c) = h * kl a c := by
  have ht : term (1-h) (1-h) = 0 := by
    unfold term
    rw [div_self (by norm_num [h,p,q] : 1-h ≠ 0),log_one,mul_zero]
  have hn : 0 ≤ h := by norm_num [h,p,q]
  unfold kl
  rw [Fintype.sum_option,erased_none b ha,erased_none b hc,ht,zero_add,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [erased_some,erased_some,scaled _ _ hn]

private theorem point_input (b : Bool) {a : Bool → ℝ} (ha : Law a)
    (hs : ∀ x, 0 < a x → 0 < reverse (true,b) x) :
    a = reverse (true,b) := by
  have he : a (!b) = 0 := by
    apply le_antisymm _ (ha.nn _)
    by_contra! hn
    have := hs _ hn
    simp [reverse] at this
  have ht := ha.total
  rw [Fintype.sum_bool] at ht
  funext x
  cases b <;> cases x <;> simp [reverse] at he ⊢ <;> linarith

/-- For erased cells, the output divergence is exactly h times the
input divergence. A revealed cell has only one admissible input. -/
theorem contract_reverse (y : Bool × Bool) :
    Contract (reverse y) (fun x => between x y) where
  ref := reverseLaw _
  kernel := fun x => betweenLaw x y
  bound := by
    intro a ha hs
    obtain ⟨flag,b⟩ := y
    cases flag with
    | true =>
      rw [point_input b ha hs,kl_self,kl_self,mul_zero]
    | false =>
      rw [erase_kl b ha (reverseLaw _), ← mul_assoc]
      have lower : 0 ≤ kl a (reverse (false,b)) := by
        have h := log_sum a _ ha.nn (reverseLaw _).nn hs (reverseLaw _).total.le
        rw [ha.total,term,div_one,log_one,mul_zero] at h
        exact h
      exact mul_le_of_le_one_left lower (by norm_num [h,p,q])

end
end PCAll.Cell
