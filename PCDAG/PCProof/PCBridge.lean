import PCProof.PCChannel

/-! # Turning two channel bounds into a recoupling of the packing -/
namespace PCAll.Channel
noncomputable section
open Removal Finset Real
open scoped Classical
variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]

def Scaled (q : Y → ℝ) (K : Y → W → ℝ) : Prop :=
  ∀ (r : Y → ℝ) (c : ℝ), 0 < c → (∀ y, 0 ≤ r y) → (∑ y, r y) ≤ c →
    (∀ y, 0 < r y → 0 < q y) →
    4 * kl (push K r) (fun w => c * push K q w) ≤ kl r (fun y => c * q y)

theorem scaled_of_sub {q : Y → ℝ} {K : Y → W → ℝ}
    (h : ∀ r : Y → ℝ, (∀ y, 0 ≤ r y) → (∑ y, r y) ≤ 1 →
     (∀ y, 0 < r y → 0 < q y) → 4 * kl (push K r) (push K q) ≤ kl r q) :
    Scaled q K := by
  intro r c hc hn hm hs
  have h₀ : (∑ y, r y / c) ≤ 1 := by
    rw [← sum_div,div_le_iff₀ hc,one_mul]
    exact hm
  have b := mul_le_mul_of_nonneg_left
    (h (fun y => r y / c) (fun y => div_nonneg (hn y) hc.le)
      h₀ (fun y hy => hs y ((hn y).lt_of_ne (fun e => by simp [← e] at hy)))) hc.le
  have e (u v : ℝ) : c * term (u/c) v = term u (c*v) := by
    unfold term
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne',div_div]
  have ep (w) : push K (fun y => r y/c) w = push K r w / c := by
    simp only [push,div_mul_eq_mul_div, sum_div]
  rw [mul_left_comm] at b
  simp only [kl, mul_sum, ep, e] at b
  simpa only [kl, mul_sum] using b

theorem push_mass (K : Y → W → ℝ) (r : Y → ℝ) (h : ∀ y, Law (K y)) :
    (∑ w, push K r w) = ∑ y, r y := by
  unfold push
  rw [sum_comm]
  simp only [← mul_sum, fun y => (h y).total, mul_one]

theorem push_nn' {K : Y → W → ℝ} {r : Y → ℝ} (hn : ∀ y, 0 ≤ r y)
    (h : ∀ y, Law (K y)) (w : W) : 0 ≤ push K r w :=
  sum_nonneg fun y _ => mul_nonneg (hn y) ((h y).nn w)

theorem line {q g f : Y → ℝ} {K : Y → W → ℝ} {c : ℝ} {U : Prop}
    [Decidable U] (hq : Law q) (hk : ∀ y, Law (K y)) (h : Scaled q K)
    (hc : 0 < c) (hf : ∀ y, 0 ≤ f y) (hm : ∑ y, f y ≤ c)
    (hs : ∀ y, 0 < f y → 0 < g y ∧ U ∧ g y = c * q y) :
    let a := fun w => if U then c * push K q w else 0
    (∀ w, 0 ≤ a w) ∧ (∀ w, 0 < push K f w → 0 < a w) ∧
      4 * kl (push K f) a ≤ kl f g := by
  intro a
  have pos (y) (hy : 0 < f y) : 0 < q y := by
    obtain ⟨hg,_,he⟩ := hs y hy
    rw [he] at hg
    exact pos_of_mul_pos_right hg hc.le
  refine ⟨fun w => by unfold a; split; exact mul_nonneg hc.le (push_nn' hq.nn hk w); exact le_rfl,
    ?_, ?_⟩
  · intro w hw
    have ex : ∃ y, 0 < f y * K y w := by
      by_contra! hh
      exact hw.not_ge (sum_nonpos fun y _ => hh y)
    obtain ⟨y,hp⟩ := ex
    have hy := pos_of_mul_pos_left hp ((hk y).nn w)
    have hw' := pos_of_mul_pos_right hp (hf y)
    unfold a
    rw [if_pos (hs y hy).2.1]
    exact mul_pos hc (sum_pos' (fun i _ => mul_nonneg (hq.nn i) ((hk i).nn w))
      ⟨y,mem_univ _,mul_pos (pos y hy) hw'⟩)
  · by_cases hu : U
    · have he : kl f g = kl f (fun y => c * q y) := by
        apply sum_congr rfl
        intro y _
        rcases (hf y).eq_or_lt with e|e
        · simp [← e,term]
        · rw [(hs y e).2.2]
      simp only [a,hu,if_true,he]
      exact h f c hc hf hm pos
    · have hz : ∀ y, f y = 0 :=
        fun y => le_antisymm (le_of_not_gt fun hy => hu (hs y hy).2.1) (hf y)
      simp [kl,term,push,hz]

theorem contracts {μ : X → ℝ} {ν : Y → ℝ} {g : X → Y → ℝ}
    (U : X → Prop) (D : Y → Prop) [DecidablePred U] [DecidablePred D]
    (q : X → Y → ℝ) (t : Y → X → ℝ) (K : X → Y → W → ℝ) (m : W → ℝ)
    (hμ : ∀ x, 0 < μ x) (hν : ∀ y, 0 < ν y)
    (hq : ∀ x, Contract (q x) (K x))
    (ht : ∀ y, Contract (t y) (fun x => K x y))
    (sq : ∀ x, Scaled (q x) (K x))
    (st : ∀ y, Scaled (t y) (fun x => K x y))
    (ml : Law m) (mp : ∀ w, 0 < m w)
    (support : ∀ x y, 0 < g x y → U x ∧ D y ∧
      g x y = μ x * q x y ∧ g x y = ν y * t y x)
    (ref : ∀ x y, ∑ w, (if U x then μ x * push (K x) (q x) w else 0) *
       (if D y then ν y * push (fun x => K x y) (t y) w else 0) / m w ≤ g x y) :
    Packing.Contracts μ ν g := by
  intro C _
  have left (x) := line (g := g x) (U := U x) (hq x).ref (hq x).kernel
    (sq x) (hμ x) (C.nn x) (C.row x) (fun y hy => by
      have h := C.supported x y hy
      obtain ⟨hu,_,he,_⟩ := support x y h
      exact ⟨h,hu,he⟩)
  have right (y) := line (g := fun x => g x y) (U := D y) (ht y).ref (ht y).kernel
    (st y) (hν y) (fun x => C.nn x y) (C.col y) (fun x hx => by
      have h := C.supported x y hx
      obtain ⟨_,hd,_,he⟩ := support x y h
      exact ⟨h,hd,he⟩)
  let T : Bridge C W := {
    u := fun w x => push (K x) (C.f x) w
    v := fun w y => push (fun x => K x y) (fun x => C.f x y) w
    k := fun w => ∑ x, push (K x) (C.f x) w
    a := fun w x => if U x then μ x * push (K x) (q x) w else 0
    b := fun w y => if D y then ν y * push (fun x => K x y) (t y) w else 0
    m := m
    un := fun w x => push_nn' (C.nn x) (hq x).kernel w
    vn := fun w y => push_nn' (fun x => C.nn x y) (ht y).kernel w
    an := fun w x => (left x).1 w
    bn := fun w y => (right y).1 w
    mn := ml.nn
    us := fun w x => (left x).2.1 w
    vs := fun w y => (right y).2.1 w
    ks := fun w _ => mp w
    uk := fun _ => rfl
    vk := fun w => by unfold push; rw [sum_comm]
    ux := fun x => push_mass _ _ (hq x).kernel
    vy := fun y => push_mass _ _ (ht y).kernel
    mt := ml.total.le
    ref := ref }
  refine ⟨T.recouple,T.mass_eq,T.halves ?_ ?_⟩
  · have h := sum_le_sum (s := univ) (fun x _ => (left x).2.2)
    rw [← mul_sum] at h
    rw [sum_comm, le_div_iff₀ (by norm_num : (0:ℝ)<4), mul_comm]
    exact h
  · have h := sum_le_sum (s := univ) (fun y _ => (right y).2.2)
    rw [← mul_sum] at h
    rw [sum_comm, le_div_iff₀ (by norm_num : (0:ℝ)<4), mul_comm, Packing.entropy,
      sum_comm (s := (univ : Finset X))]
    exact h

end
end PCAll.Channel
