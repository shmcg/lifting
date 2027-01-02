import Lifting.Balanced.PositiveStep
import Lifting.Balanced.Signed

/-! Tensorization of the two separate literal budgets. The subcubes are
chosen once, ahead of all output words and all width cutoffs. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Balanced.Positive

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

abbrev Pattern (n : ℕ) := Fin n → Option Bool

def width (s : Pattern n) : ℕ := ∑ i, width1 (s i)
def cube (s : Pattern n) (z : Word n) : ℝ := ∏ i, lit (s i) (z i)

structure Expansion (γ C : ℝ) (f : Word n → ℝ) where
  I : Type
  fin : Fintype I
  s : I → Pattern n
  c : I → ℝ
  nn : ∀ i, 0 ≤ c i
  eq : ∀ z, letI := fin
            f z = ∑ i, c i * cube (s i) z
  price : ∀ z, letI := fin
               ∑ i, γ ^ width (s i) * (c i * cube (s i) z) ≤ C

lemma cube_cons (t : Option Bool) (s : Pattern n) (b : Bool) (z : Word n) :
    cube (Fin.cons t s) (Fin.cons b z) = lit t b * cube s z := by
  simp [cube, Fin.prod_univ_succ]

lemma width_cons (t : Option Bool) (s : Pattern n) :
    width (Fin.cons t s) = width1 t + width s := by
  simp [width, Fin.sum_univ_succ]

lemma cons_norm (p : ℝ) (u : (Fin (n+1) → X) → ℝ) :
    normp p u = whole p (fun (x : Fin n → X) i => u (Fin.cons i x)) := by
  unfold normp whole
  rw [Signed.mean_cons]

lemma zero_norm {p : ℝ} (hp : 1 < p) (u : (Fin 0 → X) → ℝ) (hu : ∀ x, 0 ≤ u x)
    (x : Fin 0 → X) : normp p u = u x := by
  unfold normp
  simp only [show (fun y => |u y| ^ p) = (fun _ => |u x| ^ p) from
    funext fun y => by rw [Subsingleton.elim y x], Fintype.expect_const]
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel (by linarith : p ≠ 0),
    Real.rpow_one, abs_of_nonneg (hu x)]

lemma profile_sum (G : Gadget X Y) {I : Type} [Fintype I]
    (c : I → ℝ) (A : I → (Fin n → X) → ℝ) (B : I → (Fin n → Y) → ℝ) (z : Word n) :
    profile G (fun x y => ∑ j, c j * (A j x * B j y)) z =
     ∑ j, c j * profile G (fun x y => A j x * B j y) z := by
  simp only [profile, sum_mul, expect_sum_comm, mul_expect, mul_assoc]

lemma expansion [Nonempty X] [Nonempty Y] {G : Gadget X Y} {p γ : ℝ}
    (hp : 1 < p) (hg : 1 < γ) (st : Step G γ p)
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) :
    Nonempty (Expansion γ (normp p u * normp p v) (profile G (fun x y => u x * v y))) := by
  induction n with
  | zero =>
    let x₀ : Fin 0 → X := default
    let y₀ : Fin 0 → Y := default
    rw [zero_norm hp u hu x₀, zero_norm hp v hv y₀]
    refine ⟨⟨Unit, inferInstance, fun _ => Fin.elim0, fun _ => u x₀ * v y₀,
      fun _ => mul_nonneg (hu _) (hv _), ?_, ?_⟩⟩
    · intro z
      simp [profile, cube, x₀, y₀]
    · intro z
      simp [width, cube]
  | succ n ih =>
    let U := fun (x : Fin n → X) a => u (Fin.cons a x)
    let V := fun (y : Fin n → Y) b => v (Fin.cons b y)
    obtain ⟨S⟩ := st U V (fun _ _ => hu _) (fun _ _ => hv _)
    let := S.fin
    let E := fun i => Classical.choice (ih (S.A i) (S.B i) (S.hA i) (S.hB i))
    let : ∀ i : S.I, Fintype (E i).I := fun i => (E i).fin
    refine ⟨⟨(Σ i : S.I, (E i).I), inferInstance,
      fun j => Fin.cons (S.a j.1) ((E j.1).s j.2),
      fun j => S.w j.1 * (E j.1).c j.2, fun j => mul_nonneg (S.hw _) ((E j.1).nn _),
      ?_, ?_⟩⟩
    · intro z
      obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
      change profile G _ (Fin.cons b t) = _
      rw [Signed.profile_cons]
      change profile G (fun x y => 𝔼 a, 𝔼 r, U x a * V y r * (1 + sgn b * G.g a r)) t = _
      simp_rw [S.eq b]
      rw [profile_sum, Fintype.sum_sigma]
      apply sum_congr rfl
      intro i _
      rw [(E i).eq, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change _ = _ * cube _ (Fin.cons b t)
      rw [cube_cons]
      ring
    · intro z
      obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
      rw [cons_norm, cons_norm, Fintype.sum_sigma]
      refine le_trans ?_ (S.cost b)
      apply sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left ((E i).price t)
        (mul_nonneg (pow_nonneg (show 0 ≤ γ by linarith) (width1 (S.a i)))
          (mul_nonneg (S.hw i) (lit_nn (S.a i) b)))
      refine le_trans (le_of_eq ?_) h
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change _ * (_ * cube _ (Fin.cons b t)) = _
      rw [cube_cons, width_cons, pow_add]
      ring

end Balanced.Positive
