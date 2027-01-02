import Lifting.Revision.HCSplit
import Lifting.Revision.HCPay

noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive
open scoped BigOperators Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {p q : ℝ} {G : Gadget X Y} {n : ℕ}

/-! The simultaneous budget 1 + K D, where D is the loss of the first
moments under unit Lᵖ normalization. Both the split and the expansion are
independent of the output word. -/
namespace UnitCost

open Balanced (Word weightedMass)

def Mixed (G : Gadget X Y) (p l : ℝ) : Prop :=
  ∀ {n : ℕ} (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    weightedMass l (profile G (fun x y => u x * v y)) ≤ normp p u * normp 2 v ∧
    weightedMass l (profile G (fun x y => u x * v y)) ≤ normp 2 u * normp p v

def av (G : Gadget X Y) (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ) :=
  profile G (fun x y => u x * v y)

def gap {Z : Type} [Fintype Z] (f : Z → ℝ) := 1 - 𝔼 x, f x

lemma left_marg [Regular G] (z : Word n) (u : (Fin n → X) → ℝ) :
    profile G (fun x _ => u x) z = 𝔼 x, u x := by
  unfold profile
  simp_rw [← mul_expect]
  apply expect_congr rfl
  intro x _
  rw [Balanced.Signed.tensorMean (fun i y => G.dens (z i) (x i) y)]
  simp [G.row]

lemma right_marg [Regular G] (z : Word n) (v : (Fin n → Y) → ℝ) :
    profile G (fun _ y => v y) z = 𝔼 y, v y := by
  unfold profile
  rw [expect_comm]
  simp_rw [← mul_expect]
  apply expect_congr rfl
  intro y _
  rw [Balanced.Signed.tensorMean (fun i x => G.dens (z i) x (y i))]
  simp [G.col]

lemma av_split [Nonempty X] [Regular G] (u a b : (Fin n → X) → ℝ) (v c d : (Fin n → Y) → ℝ)
    (he : ∀ x, u x = 1 + a x + b x) (hf : ∀ y, v y = 1 + c y + d y) :
    av G u v = fun z => av G a c z + ((1 - (gap u + gap v)) +
      (av G a d z + av G b c z + av G b d z)) := by
  funext z
  have h (x) (y) : u x * v y =
      a x * c y + ((u x - 1 + v y) + (a x * d y + b x * c y + b x * d y)) := by
    rw [he,hf]
    ring
  have hh := left_marg (G := G) z (fun x => u x - 1)
  have hv := right_marg (G := G) z v
  unfold profile at hh hv
  unfold av profile gap
  simp only [h,add_mul,expect_add_distrib,hh,hv]
  rw [expect_sub_distrib,Fintype.expect_const]
  ring

variable [Nonempty X] [Nonempty Y] {l γ C : ℝ}

/-- Split the profile into a nonnegative tail-tail term and three
signed terms, each with one bounded factor. -/
theorem active_cost (hg : Combinatorial G) (hp : 1 < p) (hp2 : p ≤ 2)
    (hl : 1 < l) (hm : Mixed G p l)
    (hγ : 1 < γ) (hc : 0 < C) (H : Factors G γ p C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m : ℕ} (u : (Fin m → X) → ℝ) (v : (Fin m → Y) → ℝ),
    (∀ x, 0 ≤ u x) → (∀ y, 0 ≤ v y) → normp p u = 1 → normp p v = 1 →
    Nonempty (Expansion (min l γ) (1+K*(gap u + gap v)) (av G u v)) := by
  let : Regular G := ((good_iff_combinatorial G).mpr hg).1
  obtain ⟨A,hA,S⟩ := split_sq hp hp2
  let K := C*(1+3*A) + 6*A
  refine ⟨K,by unfold K; positivity,?_⟩
  intro m u v hu hv he hf
  have hU : 0 ≤ gap u := mean_nonneg_gap hu hp he
  have hV : 0 ≤ gap v := mean_nonneg_gap hv hp hf
  let D := gap u + gap v
  have hD : 0 ≤ D := add_nonneg hU hV
  have hp0 : 0 < min l γ := lt_min (zero_lt_one.trans hl) (zero_lt_one.trans hγ)
  have hpos (z : (Fin m → X) → ℝ) (w : (Fin m → Y) → ℝ)
      (hz : ∀ x, 0 ≤ z x) (hw : ∀ y, 0 ≤ w y) :
      Nonempty (Expansion (min l γ) (C*(normp p z*normp p w)) (av G z w)) := by
    obtain ⟨E⟩ := H _ z w hz hw
    exact ⟨E.lower_base hp0.le (min_le_right _ _)⟩
  by_cases hsmall : 3*A*D ≤ 1-D
  · obtain ⟨a,b,ha,hs,hap,hb⟩ := S u hu he
    obtain ⟨c,d,hc',ht,hcp,hd⟩ := S v hv hf
    have ha' : normp p a ^ 2 ≤ A*gap u := hap
    have hb' : normp 2 b ^ 2 ≤ A*gap u := hb
    have hc'' : normp p c ^ 2 ≤ A*gap v := hcp
    have hd' : normp 2 d ^ 2 ≤ A*gap v := hd
    have hbp : normp p b ^ 2 ≤ A*gap u :=
      (pow_le_pow_left₀ (np_nn _ _) (np_order b (zero_lt_one.trans hp) hp2) _).trans hb'
    have hx {x y : ℝ} (hu' : x^2 ≤ A*gap u) (hv' : y^2 ≤ A*gap v) : x*y ≤ A*D := by
      unfold D
      linarith only [hu',hv',sq_nonneg (x-y),mul_nonneg hA.le hU,mul_nonneg hA.le hV]
    have h₁ := ((hm a d).1).trans (hx ha' hd')
    have h₂ := ((hm b c).2).trans (hx hb' hc'')
    have h₃ := ((hm b d).1).trans (hx hbp hd')
    let R := fun z => av G a d z + av G b c z + av G b d z
    have hR : weightedMass (min l γ) R ≤ 3*A*D := by
      apply le_trans (wm_mono hp0.le (min_le_left l γ) R)
      unfold R av
      apply le_trans (wm_plus (zero_lt_one.trans hl).le _ _)
      apply le_trans (add_le_add (wm_plus (zero_lt_one.trans hl).le _ _) h₃)
      linarith only [h₁,h₂]
    rw [av_split u a b v c d hs ht]
    refine weaken (add_exp (hpos a c ha hc') (pay (le_min hl.le hγ.le) (hR.trans hsmall))) ?_
    change C * (normp p a * normp p c) + (1-D+2*weightedMass (min l γ) R) ≤ 1+K*D
    unfold K
    linarith only [hR,mul_le_mul_of_nonneg_left (hx ha' hc'') hc.le,
      mul_nonneg hc.le hD,mul_nonneg hc.le (mul_nonneg hA.le hD),hD]
  · refine weaken (hpos u v hu hv) ?_
    rw [he,hf,mul_one,mul_one]
    change C ≤ 1+K*D
    unfold K
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hc.le,
      mul_nonneg hA.le hD]

end UnitCost
end BaseLimit
