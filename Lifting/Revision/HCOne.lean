import Lifting.Revision.HCNorm

noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive
open scoped BigOperators Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {p q : ℝ} {G : Gadget X Y} {n : ℕ}

/-! Inflate the centered part of each color operator while retaining an
Lᵖ to L² contraction. We use the gap at a smaller moment on absolute values
and the spectral gap on signed inputs separately. -/
namespace UnitCost

def op (G : Gadget X Y) (s : Bool) (u : X → ℝ) (y : Y) :=
  𝔼 x, u x * G.dens s x y

variable [Nonempty X] [Nonempty Y]

omit [Nonempty X] in
lemma op_hc (hc : HC G q) (hq : 0 < q) (hq2 : q ≤ 2) (s : Bool) (u : X → ℝ) :
    (𝔼 y, op G s u y ^ 2) ≤ normp q u ^ 2 := by
  let v := op G s u
  have h : normp 2 v ^ 2 ≤ normp q u * normp q v := by
    rw [np_sq,← abs_norm (f := u),← abs_norm (f := v)]
    refine le_trans ?_ (hc s _ _ (fun _ => abs_nonneg _) (fun _ => abs_nonneg _))
    rw [expect_comm]
    refine expect_le_expect fun y _ => ?_
    calc
      v y ^ 2 = 𝔼 x, u x * v y * G.dens s x y := by
        simp_rw [mul_right_comm (u _) (v y),← expect_mul]
        rw [sq]; rfl
      _ ≤ _ := expect_le_expect fun x _ => mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans_eq (abs_mul _ _)) (G.dens_nonneg _ _ _)
  have h' := h.trans (mul_le_mul_of_nonneg_left (np_order v hq hq2) (np_nn _ _))
  have hv : normp 2 v ≤ normp q u := by nlinarith [np_nn q u]
  rw [← np_sq]
  exact pow_le_pow_left₀ (np_nn _ _) hv _

omit [Nonempty X] in
lemma op_center [Regular G] (s : Bool) (u : X → ℝ) (l : ℝ) :
    (𝔼 y, (l * (𝔼 x, u x * (G.dens s x y - 1)))^2) =
      l^2 * ((𝔼 y, op G s u y ^ 2) - (𝔼 x, u x)^2) := by
  have hu : (𝔼 y, op G s u y) = 𝔼 x, u x := by
    unfold op
    rw [expect_comm]
    simp only [← mul_expect,G.row,mul_one]
  unfold op at hu ⊢
  simp only [mul_sub,mul_one,expect_sub_distrib,mul_pow,sub_sq]
  simp only [expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
    Fintype.expect_const,hu]
  ring

omit [Nonempty X] [Nonempty Y] in
lemma single_loss [Regular G] (s : Bool) (u : X → ℝ) :
    (𝔼 y, op G s u y ^ 2) ≤ 𝔼 w, G.mass w * (G.cond u w)^2 := by
  let sel : Y × Y → Y := if s then Prod.snd else Prod.fst
  have hp (x) (a : Y → ℝ) :
      (𝔼 w, G.kernel x w * a (sel w)) = 𝔼 y, G.dens s x y * a y := by
    rw [Balanced.eprod]
    cases s
    · simp only [sel,Bool.false_eq_true,↓reduceIte,Gadget.kernel,← expect_mul,← mul_expect,
        G.row,mul_one]
    · rw [expect_comm]
      simp only [sel,↓reduceIte,Gadget.kernel,← expect_mul,G.row,one_mul]
  let v := op G s u
  have hm : (𝔼 w, G.mass w * (v (sel w))^2) = 𝔼 y, v y ^ 2 := by
    simp only [Gadget.mass,expect_mul]
    rw [expect_comm]
    simp_rw [hp _ (fun y => v y ^ 2)]
    rw [expect_comm]
    simp only [← expect_mul,G.col,one_mul]
  have ht : (𝔼 w, G.mass w * G.cond u w * v (sel w)) = 𝔼 y, v y ^ 2 := by
    simp_rw [G.mass_cond,expect_mul]
    rw [expect_comm]
    simp_rw [mul_right_comm (G.kernel _ _) (u _), ← expect_mul]
    simp_rw [hp _ v]
    simp_rw [expect_mul]
    rw [expect_comm]
    simp_rw [mul_comm (G.dens s _ _ * _) (u _),← mul_assoc,← expect_mul]
    simp only [sq,v,op]
  have h := expect_le_expect (s := univ) (f := fun w => G.mass w * G.cond u w * v (sel w)
      + G.mass w * G.cond u w * v (sel w)) (g := fun w =>
      G.mass w * G.cond u w ^ 2 + G.mass w * v (sel w)^2) (fun w _ => by
    linarith only [mul_nonneg (G.mass_nonneg w) (sq_nonneg (G.cond u w - v (sel w)))])
  simp only [expect_add_distrib,ht,hm] at h
  exact le_of_add_le_add_right h


lemma gap_algebra {a d k L t x y : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (_hk : 0 < k) (hk' : k < 1) (hl : 0 ≤ L) (ht : 0 < t)
    (hy : y ≤ 1 - t*d) (hx : x ≤ (1+L*d)^2)
    (hxy : y ≤ a+k*(x-a)) (ha : a ≤ x) :
    a + (1 + ((1-k)*t)/(L^2+2*L+t)) * (y-a) ≤ 1 := by
  have hp : 0 < L^2+2*L+t := by positivity
  have hy' : y ≤ x := by linarith only [hxy,mul_nonneg (sub_nonneg.mpr hk'.le) (sub_nonneg.mpr ha)]
  have hx' : x ≤ 1+(L^2+2*L)*d := by
    linarith only [hx,mul_nonneg (sq_nonneg L) (mul_nonneg hd (sub_nonneg.mpr hd'))]
  have hxy' : (1-k)*(y-a) ≤ x-y := by
    linarith only [hxy,mul_nonneg (sub_nonneg.mpr hk'.le) (sub_nonneg.mpr hy')]
  rw [add_mul,one_mul,div_mul_eq_mul_div,← le_sub_iff_add_le',← le_sub_iff_add_le',
    div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hxy' ht.le,
    mul_le_mul_of_nonneg_left hx' ht.le,
    mul_le_mul_of_nonneg_left hy (show 0 ≤ L^2+2*L by positivity)]

lemma np_compare_sq (f : X → ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (he : normp p f = 1) {L : ℝ}
    (hl : (2-1)*(Fintype.card X:ℝ)^(2-p) ≤ L*(p-1)) :
    (𝔼 x, f x ^ 2) ≤ (1+L*(1-(𝔼 x, |f x|)))^2 := by
  have hm := np_mean f hp.le he
  have hb := norm_gap (f := fun x => |f x|) (fun _ => abs_nonneg _) hp hp2 hl
  rw [abs_norm,abs_norm,he] at hb
  rw [← np_sq]
  exact pow_le_pow_left₀ (np_nn _ _) (by linarith) _

end UnitCost

open UnitCost
variable [Nonempty X] [Nonempty Y]

theorem hc_one (hg : Combinatorial G) (hp : threshold G < p) (hp2 : p ≤ 2) (s : Bool) :
    ∃ l : ℝ, 1 < l ∧ ∀ u : X → ℝ, (𝔼 x, u x)^2 +
      (𝔼 y, (l * (𝔼 x, u x * (G.dens s x y - 1)))^2) ≤ (normp p u)^2 := by
  obtain ⟨hq, hq2, hc⟩ := (threshold_least hg).1
  have hp1 : 1 < p := hq.trans_lt hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hGood := (good_iff_combinatorial G).mpr hg
  let : Regular G := hGood.1
  obtain ⟨k,hk,hk',hC⟩ := G.paired_contraction hGood.2
  let t := (p-threshold G)/(p-1)
  have ht : 0 < t := div_pos (sub_pos.mpr hp) (sub_pos.mpr hp1)
  let L := (2-1)*(Fintype.card X:ℝ)^(2-p)/(p-1)
  have hl : 0 ≤ L := div_nonneg (by positivity) (sub_nonneg.mpr hp1.le)
  let l := √(1 + ((1-k)*t)/(L^2+2*L+t))
  have hl' : 1 < l := by
    have h : 0 < ((1-k)*t)/(L^2+2*L+t) := by have := sub_pos.mpr hk'; positivity
    have hsq : l^2 = 1 + ((1-k)*t)/(L^2+2*L+t) := Real.sq_sqrt (by linarith)
    nlinarith [show 0 ≤ l from Real.sqrt_nonneg _]
  have bound (u : X → ℝ) (he : normp p u = 1) : (𝔼 x, u x)^2 +
      (𝔼 y, (l * (𝔼 x, u x * (G.dens s x y - 1)))^2) ≤ 1 := by
    have ha := Balanced.variance_nonneg u
    unfold Balanced.variance at ha
    have hy := (op_hc hc (zero_lt_one.trans_le hq) hq2 s u).trans
      (deficit_norm u hq hp hp2 he)
    have hx := np_compare_sq u hp1 hp2 he (L := L) (by
      unfold L
      rw [div_mul_cancel₀ _ (sub_pos.mpr hp1).ne'])
    have hxy := (single_loss (G := G) s u).trans (hC u)
    have hℓ : l^2 = 1 + ((1-k)*t)/(L^2+2*L+t) := Real.sq_sqrt (by
      have := sub_pos.mpr hk'; positivity)
    rw [op_center,hℓ]
    exact gap_algebra (d := 1-(𝔼 x, |u x|)) (sub_nonneg.mpr (np_mean u hp1.le he))
      (sub_le_self _ (expect_nonneg fun _ _ => abs_nonneg _)) hk hk' hl ht hy hx hxy
      (sub_nonneg.mp ha)
  refine ⟨l,hl',fun u => ?_⟩
  rcases (np_nn p u).eq_or_lt with h|h
  · rw [zero_np hp0 h.symm]; simp [normp,hp0.ne']
  let a := (normp p u)⁻¹
  have ha : 0 < a := inv_pos.mpr h
  have he : a * normp p u = 1 := inv_mul_cancel₀ h.ne'
  have H := bound (fun x => a * u x) ((norm_mul ha.le hp0).trans he)
  have eq (b : ℝ) : l * (a*b) = a*(l*b) := mul_left_comm _ _ _
  simp only [mul_assoc,← mul_expect,eq, mul_pow] at H
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  rw [mul_add,← mul_pow a (normp p u),he,one_pow]
  simpa only [mul_pow,← mul_expect] using H
end BaseLimit
