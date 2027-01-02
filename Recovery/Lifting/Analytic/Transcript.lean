import Lifting.Analytic.Information

/-! A transcript-indexed presentation of the public/private protocol model.
'Private' generates the path likelihoods by successive local randomized
bits. The finite type of paths is the disjoint union of the two subtrees
at each message. We retain *both* the path and the public random seed. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Arbitrary Real Finset
open scoped BigOperators Classical
variable {n : ℕ} {X Y A : Type} [Fintype X] [Fintype Y]
  {G : Gadget X Y} {z : Word n}

/-- An ordinary binary protocol after fixing its public seed. -/
inductive Private (X Y : Type) (n : ℕ) :
    (T : Type) → (T → Mat X Y n) → Prop where
  | stop : Private X Y n Unit (fun _ _ _ => 1)
  | send {L R : Type} {P : L → Mat X Y n} {Q : R → Mat X Y n}
      (r : Mat X Y n) (hl : Local r) (hr : ∀ x y, 0 ≤ r x y ∧ r x y ≤ 1)
      (yes : Private X Y n L P) (no : Private X Y n R Q) :
      Private X Y n (L ⊕ R) (Sum.elim (fun t x y => r x y * P t x y)
        (fun t x y => (1-r x y) * Q t x y))

/-- The information contribution of a transcript with likelihood M, expressed
as the sum of the two log likelihood differences on the fiber. -/
def logInfo (G : Gadget X Y) (z : Word n) (M : Mat X Y n) : ℝ :=
  profile G (fun x y => M x y * ((log (M x y) - log (colMass G z M y)) +
    (log (M x y) - log (rowMass G z M x)))) z

lemma logInfo_eq (G : Gadget X Y) (z : Word n) (M : Mat X Y n) :
    logInfo G z M = internal G z M := by
  have r : profile G (fun x y => M x y * log (rowMass G z M x)) z =
      𝔼 x, rowMass G z M x * log (rowMass G z M x) := by
    refine expect_congr rfl fun x _ => ?_
    rw [rowMass,expect_mul]
    exact expect_congr rfl fun y _ => mul_right_comm _ _ _
  have s : profile G (fun x y => M x y * log (colMass G z M y)) z =
      𝔼 y, colMass G z M y * log (colMass G z M y) := by
    unfold profile
    rw [expect_comm]
    refine expect_congr rfl fun y _ => ?_
    rw [colMass,expect_mul]
    exact expect_congr rfl fun x _ => mul_right_comm _ _ _
  rw [internal,← r,← s]
  simp only [logInfo,profile,mul_add,mul_sub,sub_mul,add_mul,expect_add_distrib,expect_sub_distrib]
  ring

private lemma splitSum {L R : Type} [Fintype L] [Fintype R] (ft : Fintype (L ⊕ R))
    (v : L ⊕ R → ℝ) : (∑ t ∈ @Finset.univ _ ft, v t) =
      (∑ i, v (.inl i)) + (∑ i, v (.inr i)) := by
  rw [Subsingleton.elim ft (instFintypeSum L R)]
  exact Fintype.sum_sum_type v

lemma Private.realize {T : Type} {P : T → Mat X Y n} (h : Private X Y n T P)
    [ft : Fintype T] (G : Gadget X Y) (z : Word n) (M : Mat X Y n) (f : T → A) :
    Runs G z A M (fun a x y => ∑ t, P t x y * atom (f t) a)
      (∑ t, internal G z (fun x y => M x y * P t x y)) := by
  revert ft
  induction h generalizing M with
  | stop =>
    rename_i f
    intro ft
    have hu := Subsingleton.elim ft (inferInstanceAs (Fintype Unit))
    rw [hu]
    simpa using (Runs.leaf (G := G) (z := z) M (f ()))
  | @send L R P Q r hl hr yes no iy ino =>
    rename_i f
    intro ft
    let : Fintype L := Fintype.ofInjective (Sum.inl : L → L ⊕ R) Sum.inl_injective
    let : Fintype R := Fintype.ofInjective (Sum.inr : R → L ⊕ R) Sum.inr_injective
    have hu := iy (fun x y => M x y * r x y) (fun t => f (.inl t))
    have hv := ino (fun x y => M x y * (1-r x y)) (fun t => f (.inr t))
    have hs := Runs.send M r hl hr hu hv
    convert hs using 1
    · funext a x y
      rw [splitSum ft]
      simp only [Sum.elim_inl,Sum.elim_inr,mul_sum,mul_assoc]
    · rw [splitSum ft]
      simp only [Sum.elim_inl,Sum.elim_inr,mul_assoc]


variable {R : Type} [Fintype R] {T : R → Type} [∀ r, Fintype (T r)]

/-- Information in bits, averaged over public seeds. Here P r t x y is the
conditional probability of path t at fixed seed r. -/
def transcriptIC (G : Gadget X Y) (z : Word n) (p : R → ℝ)
    (P : (r : R) → T r → Mat X Y n) : ℝ :=
  (∑ r, p r * ∑ t, logInfo G z (P r t)) / log 2

/-- The full statement for joint sampling of the public seed and the path.
No input of the protocol is fixed by a promise in the simulation. -/
theorem joint_transcript {γ p₀ : ℝ} (hγ : 1 < γ)
    (hp₀ : 1 < p₀) (hp₂ : p₀ ≤ 2) (hr : PositiveRecovery G γ p₀)
    (z : Word n) (p : R → ℝ) (hp : ∀ r, 0 ≤ p r) (hs : ∑ r, p r = 1)
    (P : (r : R) → T r → Mat X Y n) (h : ∀ r, Private X Y n (T r) (P r)) :
    ∃ q, Reads z (Σ r, T r) (fun w t => p t.1 * profile G (P t.1 t.2) w) q ∧
      q ≤ transcriptIC G z p P / (2 * (log γ / log 2)) := by
  obtain ⟨x,y,_⟩ := G.onto false
  let : Nonempty X := ⟨x⟩
  let : Nonempty Y := ⟨y⟩
  have hw : HasMeanWidth G γ := meanWidth hγ hp₀ hp₂ hr
  let F := fun (r : R) (s : Σ i, T i) x y =>
    ∑ t, P r t x y * atom (Sigma.mk r t) s
  let c := fun r => ∑ t, internal G z (P r t)
  have run (r : R) : Runs G z (Σ i, T i) (fun _ _ => 1) (F r) (c r) := by
    simpa only [one_mul,F,c] using (h r).realize G z (fun _ _ => 1) (Sigma.mk r)
  obtain ⟨q,hq,he⟩ := transcript_sampler (Runs.publicCoin _ p hp hs F c run) hw
  have mass (s : Σ r, T r) (x y) : ∑ i, p i * F i s x y = p s.1 * P s.1 s.2 x y := by
    let m := fun t : Σ i, T i => p t.1 * P t.1 t.2 x y * atom t s
    have hm : ∑ t, m t = p s.1 * P s.1 s.2 x y := by simp [m,atom]
    rw [← hm,Fintype.sum_sigma]
    simp only [F,m,mul_sum,mul_assoc]
  refine ⟨q,?_,?_⟩
  · convert hq using 1
    funext w s
    simp only [profile,mass,mul_expect,mul_assoc]
  · have hh := log_pos (by norm_num : (1:ℝ) < 2)
    have ht : 0 < 2 * (log γ / log 2) := mul_pos (by norm_num) (div_pos (log_pos hγ) hh)
    rw [le_div_iff₀ ht,transcriptIC,le_div_iff₀ hh]
    simp only [logInfo_eq]
    rw [show q * (2 * (log γ / log 2)) * log 2 = 2 * log γ * q by field_simp]
    exact he

end Pointwise
