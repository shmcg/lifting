import Lifting.Arbitrary.Positive
import Lifting.Arbitrary.Expansion

/-! The same orientation mixture gives a signed Fourier bound at an exponent
strictly below two. The coefficient from a free coordinate uses the means,
whereas the coefficient containing that coordinate uses the differences.
Thus the price of a difference can be charged directly to the energy gap. -/
noncomputable section
namespace Arbitrary.Positive
open Finset Balanced.Positive Balanced.Positive.Config
open Balanced (Word chi fourier sgn weightedMass)
open scoped BigOperators
set_option linter.concreteInstances false
variable {X Y Ω α : Type} [Fintype X] [Fintype Y] [Fintype Ω]
  [Nonempty X] [Nonempty Y] [Fintype α] [Nonempty α]
  {G : Gadget X Y} {w : Ω → ℝ} {κ : ℝ} {n : ℕ}

def FourierBudget (G : Gadget X Y) (l q : ℝ) : Prop :=
  ∀ {n : ℕ} (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    weightedMass l (profile G (fun x y => u x * v y)) ≤ normp q u * normp q v

private lemma mass_split (l : ℝ) (f : Word (n+1) → ℝ) (F D : Word n → ℝ)
    (h : ∀ b z, f (Fin.cons b z) = F z + sgn b * D z) :
    weightedMass l f = weightedMass l F + l * weightedMass l D := by
  have hm (s : Mask n) : fourier f (next s) = fourier F s := by
    unfold fourier
    rw [Balanced.Signed.mean_cons]
    apply expect_congr rfl
    intro z _
    simp only [h, shift_chi]
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    norm_num [sgn]
    ring
  have hd (s : Mask n) : fourier f (insert 0 (next s)) = fourier D s := by
    have hc (b : Bool) (z : Word n) :
        chi (insert 0 (next s)) (Fin.cons b z) = sgn b * chi s z := by
      rw [← shift_chi s b z]
      unfold chi
      rw [prod_insert (not_mem_next _), Fin.cons_zero]
    unfold fourier
    rw [Balanced.Signed.mean_cons]
    apply expect_congr rfl
    intro z _
    simp only [h, hc]
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    norm_num [sgn]
    ring
  unfold weightedMass
  rw [sum_masks, mul_sum, add_comm]
  have hn (s : Mask n) : (next s).card = s.card := by simp [next]
  simp only [hm, hd, card_insert_of_notMem (not_mem_next _), hn, pow_succ']
  simp only [mul_assoc]

private lemma mass_sum {l : ℝ} (hl : 0 ≤ l) (hw : ∀ i, 0 ≤ w i)
    (f : Ω → Word n → ℝ) :
    weightedMass l (fun z => ∑ i, w i * f i z) ≤ ∑ i, w i * weightedMass l (f i) := by
  simp only [weightedMass, fourier, sum_mul, expect_sum_comm, mul_sum]
  rw [sum_comm (s := (univ : Finset Ω))]
  refine sum_le_sum fun s _ => ?_
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (pow_nonneg hl _)) ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [mul_assoc, ← mul_expect, abs_mul, abs_of_nonneg (hw i)]
  exact le_of_eq (by ring)

variable [cfg : Config]

private lemma signed_finite_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hn : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-b) (u : X → ℝ) :
    (𝔼 x, u x)^2 + b*((𝔼 x, (u x)^2)-(𝔼 x, u x)^2) ≤ (normp p u)^2 := by
  have h := finite_bound hb hb' hn (fun x => |u x|) (fun x => abs_nonneg _)
  simp only [sq_abs, normp, abs_abs] at h
  have h₁ : |𝔼 x, u x| ≤ 𝔼 x, |u x| := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      abs_div, show |(Fintype.card X:ℝ)| = _ from abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
    (sub_nonneg.mpr hb')
  rw [sq_abs] at h₂
  unfold normp
  linarith only [h, h₂]

private def price (w : Ω → ℝ) (j : Ω × Bool) : ℝ :=
  if j.2 then w j.1 * a else w j.1

omit [Fintype Ω] in
private lemma price_nn (hw : ∀ i, 0 ≤ w i) (j : Ω × Bool) : 0 ≤ price w j := by
  unfold price
  split
  · exact mul_nonneg (hw _) a_pos.le
  · exact hw _

private def component (S : Side X Ω w κ) (u : α → X → ℝ) (j : Ω × Bool) (x : α) : ℝ :=
  if j.2 then S.d j.1 (u x) else S.m j.1 (u x)

private lemma component_bound (S : Side X Ω w κ) (hw : ∀ i, 0 ≤ w i)
    (hκ : 0 ≤ κ) (hκ' : a*κ ≤ 1)
    (hn : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-a*κ)
    (u : α → X → ℝ) :
    (∑ j, price w j * normp p (component S u j)^2) ≤ (whole p u)^2 := by
  rw [← repeated]
  conv_lhs => simp only [← lp_eq_normp]
  refine mixed (unif_law α) _ (price_nn hw) (component S u) (fun x => normp p (u x)) ?_
  intro x
  refine le_trans (le_of_eq ?_) ((S.energy (u x) a a_one).trans
    (signed_finite_bound (mul_nonneg a_pos.le hκ) hκ' hn (u x)))
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, price, component, Bool.false_eq_true, ↓reduceIte]
  ring

omit [Nonempty X] [Nonempty Y] in
private lemma split_bound (P : Pairing G Ω κ)
    (u : (Fin (n+1) → X) → ℝ) (v : (Fin (n+1) → Y) → ℝ) :
    let U := fun (x : Fin n → X) i => u (Fin.cons i x)
    let V := fun (y : Fin n → Y) j => v (Fin.cons j y)
    weightedMass a (profile G (fun x y => u x * v y)) ≤
      ∑ j, price P.w j * weightedMass a
        (profile G (fun x y => component P.A U j x * component P.B V j y)) := by
  intro U V
  let F (j : Ω × Bool) := profile G (fun x y => component P.A U j x * component P.B V j y)
  let f (i : Ω) (z : Word (n+1)) := F (i,false) (Fin.tail z) + sgn (z 0) * F (i,true) (Fin.tail z)
  have he : profile G (fun x y => u x * v y) = fun z => ∑ i, P.w i * f i z := by
    funext z
    obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
    change profile G _ (Fin.cons b t) = ∑ i, P.w i * f i (Fin.cons b t)
    rw [Signed.profile_cons]
    change profile G (fun x y => 𝔼 i, 𝔼 j, U x i * V y j * G.dens b i j) t = _
    simp_rw [P.eq]
    simp only [f, F, Fin.tail_cons, Fin.cons_zero, component, Bool.false_eq_true,
      ↓reduceIte, profile, sum_mul, expect_sum_comm, mul_add, add_mul, expect_add_distrib,
      mul_expect, mul_assoc]
  rw [he, Fintype.sum_prod_type]
  refine le_trans (mass_sum a_pos.le P.nn f) (sum_le_sum fun i _ => ?_)
  rw [mass_split a (f i) (F (i,false)) (F (i,true)) (by intro b z; simp [f])]
  simp only [Fintype.sum_bool, price, Bool.false_eq_true, ↓reduceIte, F]
  exact le_of_eq (by ring)

/-- Tensorization for signed factors using the one-letter contraction with
the very same exponent that pays for positive recovery. -/
theorem signed_budget (P : Pairing G Ω κ) (hκ : 0 ≤ κ) (hκ' : a*κ ≤ 1)
    (hX : (2-p)*((Fintype.card X:ℝ)+2) ≤ 1-a*κ)
    (hY : (2-p)*((Fintype.card Y:ℝ)+2) ≤ 1-a*κ) : FourierBudget G a p := by
  intro n u v
  induction n with
  | zero =>
    have h (Z : Type) [Fintype Z] (u : (Fin 0 → Z) → ℝ) :
        normp p u = |u default| := by
      simpa only [normp, abs_abs] using
        (zero_norm p1 (fun x => |u x|) (fun _ => abs_nonneg _) default)
    simp [weightedMass, fourier, chi, profile, h, abs_mul, Subsingleton.elim (default : Mask 0) ∅]
  | succ n ih =>
    let U := fun (x : Fin n → X) i => u (Fin.cons i x)
    let V := fun (y : Fin n → Y) j => v (Fin.cons j y)
    let A j := normp p (component P.A U j)
    let B j := normp p (component P.B V j)
    have hwu : 0 ≤ whole p U := by rw [← repeated]; exact lp_nonneg (unif_law _) _
    have hwv : 0 ≤ whole p V := by rw [← repeated]; exact lp_nonneg (unif_law _) _
    rw [cons_norm, cons_norm]
    refine le_trans (split_bound P u v) (le_trans ?_ ((weighted_cs _ A B (price_nn P.nn)).trans
      (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hwu,component_bound P.A P.nn hκ hκ' hX U⟩)
      (Real.sqrt_le_iff.mpr ⟨hwv,component_bound P.B P.nn hκ hκ' hY V⟩) (Real.sqrt_nonneg _) hwu)))
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _ _) (price_nn P.nn j)

private lemma l2_bound (u : α → ℝ) : normp p u ≤ √(𝔼 x, u x^2) := by
  have h := lp_sq_le (unif_law α) u
  rw [lp_eq_normp, en, avg_unif] at h
  exact Real.le_sqrt_of_sq_le h

theorem signed_of_budget {l : ℝ} (h : FourierBudget G l p) : SignedRecovery G l := by
  intro n u v
  exact (h u v).trans (mul_le_mul (l2_bound u) (l2_bound v) (np_nn _ _) (Real.sqrt_nonneg _))

omit cfg in
theorem calibrated (hκ : 0 ≤ κ) (hlt : κ < 1) (P : Pairing G Ω κ) :
    ∃ p γ l : ℝ, 1 < p ∧ p < 2 ∧ 1 < γ ∧ 1 < l ∧ Step G γ p ∧
      FourierBudget G l p ∧ SignedRecovery G l := by
  let δ := (1-κ)/32
  have hδ : 0 < δ := by unfold δ; linarith
  have hδ' : δ ≤ 1/10 := by unfold δ; linarith
  let n := (Fintype.card X:ℝ) + Fintype.card Y + 2
  have hn : 1 ≤ n := by unfold n; have : 0 ≤ (Fintype.card X:ℝ) := by positivity
                        have : 0 ≤ (Fintype.card Y:ℝ) := by positivity
                        linarith
  have hn' : 0 < n := by linarith
  let t := δ / n
  have ht : 0 < t := div_pos hδ hn'
  have ht' : t ≤ δ := div_le_self hδ.le hn
  obtain ⟨N,hN⟩ := exists_nat_gt (32 / δ)
  let inner : Config := ⟨2-t,δ,N,by linarith,by linarith,hδ,hδ',
    ((div_lt_iff₀ hδ).mp hN).le⟩
  have hlim : δ ≤ 1 - a * κ := by
    change δ ≤ 1 - (1+16*δ)*κ
    have : δ*κ ≤ δ := mul_le_of_le_one_right hδ.le hlt.le
    unfold δ at *
    linarith
  have hcap (k : ℝ) (hk : k ≤ n) : (2 - p)*k ≤ 1-a*κ := by
    change (2 - (2-t))*k ≤ 1-a*κ
    rw [sub_sub_cancel]
    apply le_trans (mul_le_mul_of_nonneg_left hk ht.le)
    rw [show t = δ/n from rfl, div_mul_cancel₀ _ hn'.ne']
    exact hlim
  have hx := hcap ((Fintype.card X:ℝ)+2)
    (by unfold n; linarith [show (0:ℝ) ≤ Fintype.card Y by positivity])
  have hy := hcap ((Fintype.card Y:ℝ)+2)
    (by unfold n; linarith [show (0:ℝ) ≤ Fintype.card X by positivity])
  have H : FourierBudget G a p := signed_budget P hκ (by linarith) hx hy
  refine ⟨p,gain,a,p1,p2,gain_gt,?_,step_fixed P hκ (by linarith) ?_ hx hy,
    H,signed_of_budget H⟩
  · change 1 < 1 + 16*δ
    linarith
  · change 2-(2-t) ≤ δ
    linarith

end Arbitrary.Positive
