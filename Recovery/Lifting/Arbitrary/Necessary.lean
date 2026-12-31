import Lifting.Arbitrary.NecLaw

/-! If one color is disconnected, the two players share a nonconstant
sign under that color. Parity on independent coordinates amplifies the
difference between that law and any nontrivial mixture of the colors. -/
noncomputable section
namespace Arbitrary
open Finset
open scoped BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

namespace Nec

private def posPart (f : X → ℝ) (x : X) : ℝ := (1 + f x)/2
private def negPart (f : X → ℝ) (x : X) : ℝ := (1 - f x)/2

private lemma test_sign (P : X → Y → ℝ)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ) :
    test P u v =
      test P (posPart u) (posPart v) - test P (posPart u) (negPart v)
      - test P (negPart u) (posPart v) + test P (negPart u) (negPart v) := by
  simp only [test, ← expect_add_distrib, ← expect_sub_distrib]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  unfold posPart negPart
  ring

lemma Close.sign {P Q : X → Y → ℝ} (h : Close P Q)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, (u x)^2 = 1) (hv : ∀ y, (v y)^2 = 1) :
    test P u v - test Q u v ≤ 1/2 := by
  have hp {α : Type} (f : α → ℝ) (hf : ∀ z, (f z)^2 = 1) (x) :
      posPart f x = 0 ∨ posPart f x = 1 := by
    rcases sq_eq_one_iff.mp (hf x) with hx|hx <;> norm_num [posPart,hx]
  have hn {α : Type} (f : α → ℝ) (hf : ∀ z, (f z)^2 = 1) (x) :
      negPart f x = 0 ∨ negPart f x = 1 := by
    rcases sq_eq_one_iff.mp (hf x) with hx|hx <;> norm_num [negPart,hx]
  rw [test_sign P u v, test_sign Q u v]
  linarith only [(abs_le.mp (h n _ _ (hp u hu) (hp v hv))).2,
    (abs_le.mp (h n _ _ (hp u hu) (hn v hv))).1,
    (abs_le.mp (h n _ _ (hn u hu) (hp v hv))).1,
    (abs_le.mp (h n _ _ (hn u hu) (hn v hv))).2]

def corr (D : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) :=
  𝔼 x, 𝔼 y, u x * v y * D x y

def par (u : X → ℝ) (x : Fin n → X) := ∏ i, u (x i)

omit [Fintype X] in
lemma par_sign (u : X → ℝ) (hu : ∀ x, (u x)^2 = 1) (x : Fin n → X) :
    (par u x)^2 = 1 := by
  unfold par
  rw [← prod_pow]
  exact prod_eq_one fun _ _ => hu _

lemma test_par (P : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) (n : ℕ) :
    test (n := n) P (par u) (par v) = (corr P u v)^n := by
  unfold test par corr
  simp only [← prod_mul_distrib]
  have hy (x : Fin n → X) :
      (𝔼 y : Fin n → Y, ∏ i, u (x i) * v (y i) * P (x i) (y i)) =
        ∏ i, 𝔼 y, u (x i) * v y * P (x i) y :=
    Balanced.Signed.tensorMean (fun i b => u (x i) * v b * P (x i) b)
  simp_rw [hy]
  rw [Balanced.Signed.tensorMean (fun _ a => 𝔼 y, u a * v y * P a y)]
  simp

private lemma shared_sign {P Q : X → Y → ℝ} (h : Close P Q)
    (hQ : ∀ x y, 0 < Q x y) (hQ1 : (𝔼 x, 𝔼 y, Q x y) = 1)
    (u : X → ℝ) (v : Y → ℝ) (hu : ∀ x, (u x)^2 = 1) (hv : ∀ y, (v y)^2 = 1)
    (hc : corr P u v = 1) (x : X) (y : Y) : u x = v y := by
  by_contra hne
  have ha (z : X) (w : Y) : u z * v w * Q z w ≤ Q z w := by
    apply mul_le_of_le_one_left (hQ z w).le
    nlinarith only [sq_nonneg (u z - v w),hu z,hv w]
  have hb : u x * v y * Q x y < Q x y := by
    apply mul_lt_of_lt_one_left (hQ x y)
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),hu x,hv y]
  have hr : corr Q u v < 1 := by
    unfold corr
    rw [← hQ1]
    refine expect_lt_expect (fun z _ => expect_le_expect fun w _ => ha z w) ?_
    exact ⟨x,mem_univ _,expect_lt_expect (fun w _ => ha x w) ⟨y, mem_univ _, hb⟩⟩
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) hr
  have hs := h.sign (n := k) (par u) (par v) (par_sign u hu) (par_sign v hv)
  rw [test_par, test_par, hc, one_pow] at hs
  linarith only [hk, hs]

theorem connected (G : Gadget X Y) (b : Bool) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (h : Close (G.dens b) (mix G b t)) : Connected G b := by
  intro f g he x y
  let u := fun z => if f z = f x then (1:ℝ) else -1
  let v := fun w => if g w = f x then (1:ℝ) else -1
  have hu : ∀ z, (u z)^2 = 1 := by intro z; unfold u; split <;> norm_num
  have hv : ∀ w, (v w)^2 = 1 := by intro w; unfold v; split <;> norm_num
  have hc : corr (G.dens b) u v = 1 := by
    refine Eq.trans ?_ (G.dens_mean b)
    refine expect_congr rfl fun z _ => expect_congr rfl fun w _ => ?_
    by_cases hz : G.g z w = b
    · have hw : u z = v w := by simp only [u, v, he z w hz]
      rw [hw, ← sq, hv, one_mul]
    · simp only [Gadget.dens, Gadget.edge, ite_eq_right hz, zero_div, mul_zero]
  have hs := shared_sign h (mix_pos G b ht ht') (mix_mean G b t) u v hu hv hc x y
  by_contra hxy
  norm_num [u,v,Ne.symm hxy] at hs

end Nec

/-- A single positive noise level at which every rectangle passes the
constant-word test forces biregularity and connectivity of each color. -/
theorem good_of_stable [Nonempty X] [Nonempty Y] (G : Gadget X Y) (h : Stable G) : Good G := by
  obtain ⟨_,ht,ht',hc⟩ := Nec.close_of_stable G h
  exact ⟨Nec.regular G ht ht' hc, fun b => Nec.connected G b ht ht' (hc b)⟩

end Arbitrary
