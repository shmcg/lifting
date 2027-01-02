import Lifting.Analytic.HCInterpolate

/-! A finite dyadic decomposition avoids any passage to a limit of expansions.
On each piece we interpolate the $q$-norm with a uniform bound. -/
noncomputable section
namespace BaseLimit
open Finset Real Arbitrary Arbitrary.Nec Balanced.Positive Filter Topology
open scoped Classical BigOperators
variable {γ p C : ℝ} {X Y : Type} [Fintype X] [Fintype Y]

variable {q s : ℝ}

def ratio (p q s : ℝ) := (2 : ℝ) ^ (1-p*s/q)
def layerCost (p q s : ℝ) := (2 : ℝ) / (1-ratio p q s)

lemma ratio_lt (hq : 0 < q) (h : q < p*s) : ratio p q s < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr ((one_lt_div hq).mpr h))

lemma layerCost_pos (hq : 0 < q) (h : q < p*s) : 0 < layerCost p q s :=
  div_pos (by norm_num) (sub_pos.mpr (ratio_lt hq h))

lemma geom_price (hq : 0 < q) (h : q < p*s) (m : ℕ) :
    (∑ i : Fin m, 2 * ratio p q s ^ i.val) ≤ layerCost p q s := by
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun i => ratio p q s ^ i)]
  unfold layerCost
  rw [le_div_iff₀ (sub_pos.mpr (ratio_lt hq h)),mul_assoc,geom_sum_mul_neg]
  have hz : 0 ≤ ratio p q s ^ m := pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
  linarith

lemma cost_piece {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (_hq : 0 < q) (hs : 0 < s) (hs' : s < 1) :
    (2*A*B^(1-p/q))^s * (2*A*B)^(1-s) = 2*A*B^(1-p*s/q) := by
  have ht : 0 ≤ 2*A := by positivity
  rw [Real.mul_rpow ht (Real.rpow_nonneg hB.le _),Real.mul_rpow ht hB.le,
    mul_mul_mul_comm,← Real.rpow_add_of_nonneg ht hs.le (sub_nonneg.mpr hs'.le),
    add_sub_cancel,Real.rpow_one,← Real.rpow_mul hB.le,← Real.rpow_add hB]
  congr 2
  ring

lemma level_bound {f g : X → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hq : 0 < q) (hp : q ≤ p) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (he : normp p f = A) (hle : ∀ x, g x = 0 ∨ (A*B ≤ g x ∧ g x = f x)) :
    normp q g ≤ A*B^(1-p/q) := by
  apply (Real.rpow_le_rpow_iff (np_nn _ _) (mul_nonneg hA.le (Real.rpow_nonneg hB.le _)) hq).mp
  rw [norm_rpow hg hq]
  have eq : (A*B^(1-p/q))^q = (A*B)^(q-p) * 𝔼 x, f x^p := by
    rw [← norm_rpow hf (hq.trans_le hp),he,Real.mul_rpow hA.le hB.le,
      Real.mul_rpow hA.le (Real.rpow_nonneg hB.le _),← Real.rpow_mul hB.le,
      show (1-p/q)*q = q-p by field_simp,
      mul_right_comm _ _ (A^p),← Real.rpow_add hA,sub_add_cancel]
  rw [eq,mul_expect]
  refine expect_le_expect fun x _ => ?_
  rcases hle x with h|⟨h,e⟩
  · rw [h,Real.zero_rpow hq.ne']
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hf _) _)
  · rw [e] at h ⊢
    have hh := Real.rpow_le_rpow_of_nonpos (mul_pos hA hB) h (sub_nonpos.mpr hp)
    have hx : 0 < f x := (mul_pos hA hB).trans_le h
    have a := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hx.le p)
    rwa [← Real.rpow_add hx,sub_add_cancel] at a

variable [Nonempty X]
lemma layers {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hq : 0 < q) (hp : q < p)
    (hs : 0 < s) (hs' : s < 1) (h : q < p*s) :
    ∃ (m : ℕ) (g : Fin m → X → ℝ) (B : Fin m → ℝ),
      (∀ i x, 0 ≤ g i x) ∧ (∀ i, 0 ≤ B i) ∧ (∀ i x, g i x ≤ B i) ∧
      (∀ x, f x = ∑ i, g i x) ∧
      (∑ i, normp q (g i)^s * B i^(1-s)) ≤ layerCost p q s * normp p f := by
  let A := normp p f
  rcases (np_nn p f).eq_or_lt with hA|hA
  · have hz := norm_rpow hf (hq.trans hp)
    rw [← hA,Real.zero_rpow (hq.trans hp).ne'] at hz
    refine ⟨0,fun _ _ => 0,fun _ => 0,by simp,by simp,by simp,?_,by simp [← hA]⟩
    intro x
    have ht := (expect_eq_zero_iff_of_nonneg (fun x _ => Real.rpow_nonneg (hf x) p)).mp hz.symm x (mem_univ x)
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact (hf x).eq_or_lt.resolve_right (fun h' => (Real.rpow_pos_of_pos h' p).ne' ht) |>.symm
  have hA' : 0 < A := hA
  have hx (x : X) : ∃ i : ℕ, (i = 0 ∨ A * 2^i ≤ f x) ∧ f x ≤ 2*A*2^i := by
    rcases le_total (f x) A with ht|ht
    · exact ⟨0,Or.inl rfl,by rw [pow_zero]; linarith⟩
    obtain ⟨i,a,b⟩ := exists_nat_pow_near ((one_le_div hA').mpr ht) (show (1:ℝ) < 2 by norm_num)
    rw [le_div_iff₀ hA'] at a
    rw [div_lt_iff₀ hA',pow_succ] at b
    exact ⟨i,Or.inr (by linarith),by linarith⟩
  choose l hl hu using hx
  let m := univ.sup l + 1
  let g (i : Fin m) (x : X) := if l x = i.val then f x else 0
  let B (i : Fin m) := 2*A*2^i.val
  have ng (i) (x) : 0 ≤ g i x := by unfold g; split; exact hf x; exact le_rfl
  have nB (i) : 0 ≤ B i := by unfold B; positivity
  have bd (i) (x) : g i x ≤ B i := by
    unfold g
    split
    · rename_i hh
      unfold B
      rw [← hh]
      exact hu x
    · exact nB i
  refine ⟨m,g,B,ng,nB,bd,?_,?_⟩
  · intro x
    let i : Fin m := ⟨l x,Nat.lt_succ_of_le (le_sup (mem_univ x))⟩
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [g,i]
    · intro j _ hji
      exact ite_eq_right_iff.mpr fun he => False.elim (hji (Fin.ext he.symm))
  refine le_trans (b := ∑ i : Fin m, (2*ratio p q s ^ i.val)*A) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    have hg : normp q (g i) ≤ 2*A*((2:ℝ)^i.val)^(1-p/q) := by
      by_cases hi : i.val = 0
      · simpa [B,hi] using bound_norm (ng i) (nB i) hq (bd i)
      have hlo (x) : g i x = 0 ∨ A*2^i.val ≤ g i x ∧ g i x = f x := by
        unfold g
        split
        · rename_i hh
          exact Or.inr ⟨by rw [← hh]; exact (hl x).resolve_left (hh.symm ▸ hi),rfl⟩
        · exact Or.inl rfl
      exact (level_bound hA' (by positivity) hq hp.le hf (ng i) rfl hlo).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (np_nn _ _) hg hs.le)
      (Real.rpow_nonneg (nB i) (1-s))) ?_
    unfold B ratio
    rw [cost_piece hA'.le (by positivity) hq hs hs',← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm (i.val:ℝ)]
    exact le_of_eq (by ring)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (geom_price hq h m) hA'.le

end BaseLimit
