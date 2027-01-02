module

public import Lifting.Balanced.Smooth.Branch
public import Lifting.Balanced.Smooth.Stack
public import Lifting.Balanced.Smooth.SwitchOps
public import Lifting.Balanced.Smooth.SwitchTransfer
public import Lifting.Balanced.Smooth.Attempt

@[expose] public section

/-!
# Assembling the starting approximation

The recursion below takes place in Loewner order throughout. It gives one
finite sum of synchronized frames that works in every direction simultaneously.
An attempt is the object in Branch.lean, indexed by its time and input matrix.
-/

noncomputable section
namespace SmoothLift.Branch
set_option linter.concreteInstances false
open Matrix
open scoped MatrixOrder

variable {α r : Type} [Fintype r] [DecidableEq r]
variable {m : ℕ} {K : ℝ → Space α r →ₗ[ℝ] Space α r}
    {Good : Space α r → Space α r → Prop}

/-- Finite sums of individual successes, including the empty sum. -/
inductive Family (Good : Space α r → Space α r → Prop) :
    Space α r → Space α r → Prop
  | zero : Family Good 0 0
  | one {x y} : Good x y → Family Good x y
  | add {x y z w} : Family Good x y → Family Good z w → Family Good (x+z) (y+w)

omit [Fintype r] [DecidableEq r] in
lemma family_sum {ι : Type} (s : Finset ι) (x y : ι → Space α r)
    (h : ∀ i, Family Good (x i) (y i)) :
    Family Good (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Family.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

def delay (m : ℕ) : ℝ := 1 / (16 * 2^m)
def syncLoss (m : ℕ) : ℝ := Real.exp (-32 * 2^m)
def rate (m t : ℕ) (a : ℝ) : ℝ := 8 * (a - 1/4) + t * (8 * delay m + syncLoss m)

lemma nonneg_rate (m t : ℕ) {a : ℝ} (ha : 1/4 ≤ a) : 0 ≤ rate m t a := by
  have := sub_nonneg.mpr ha
  unfold rate delay syncLoss
  positivity

lemma delay_bound {a M : ℝ} {P : Space α r}
    (A : Attempt m K Good a M P) (hP : 0 ≤ K a P)
    (hq : ∀ i, 0 ≤ K (A.t i) (A.Q i)) :
    ∑ i, (A.t i - a) • K (A.t i) (A.Q i) ≤ delay m • K a P := by
  have hc : ∑ i, K (A.t i) (A.Q i) ≤ K a P :=
    (le_add_of_nonneg_left (A.kept_nonneg.trans A.kept_le)).trans A.conserve.le
  have hq0 : K (A.t 0) (A.Q 0) ≤ K a P :=
    (Finset.single_le_sum (f := fun i => K (A.t i) (A.Q i))
      (fun i _ => hq i) (Finset.mem_univ 0)).trans hc
  have hfirst := (smul_le_smul_of_nonneg_right A.time_zero (hq 0)).trans
    (smul_le_smul_of_nonneg_left hq0 (by positivity))
  have htail : (∑ i : Fin m, (A.t i.succ - a) • K (A.t i.succ) (A.Q i.succ)) ≤
      (1 / (32 * 2^m) * ∑ i : Fin m, (2:ℝ)^(i.val+2) * Tree.discard i.val) • K a P := by
    rw [Finset.mul_sum, Finset.sum_smul]
    apply Finset.sum_le_sum
    intro i _
    refine (smul_le_smul_of_nonneg_right (A.time_succ i) (hq _)).trans ?_
    refine (smul_le_smul_of_nonneg_left (A.mass_succ i) (by positivity)).trans ?_
    rw [smul_smul]
    exact le_of_eq (by congr 1; ring)
  rw [Fin.sum_univ_succ]
  refine (add_le_add hfirst htail).trans ?_
  rw [← add_smul]
  apply smul_le_smul_of_nonneg_right _ hP
  unfold delay
  field_simp
  linarith [Tree.weighted_discard_sum m]

/-- Uniform hypotheses about the terminal propagation and a local attempt. -/
structure Setup (m : ℕ) (K : ℝ → Space α r →ₗ[ℝ] Space α r)
    (Good : Space α r → Space α r → Prop) : Prop where
  pos : ∀ a, 1/4 ≤ a → a < 1/2 → Monotone (K a)
  unit : ∀ a, 1/4 ≤ a → a < 1/2 → K a 1 = 1
  build : ∀ {a M : ℝ} {P : Space α r}, 1/4 ≤ a → a < 3/8 → 0 ≤ M →
      0 ≤ P → P ≤ M • (1:Space α r) → Nonempty (Attempt m K Good a M P)

omit [Fintype r] in
lemma propagate (H : Setup m K Good) {a M : ℝ} {P : Space α r} (ha : 1/4 ≤ a)
    (hb : a < 1/2) (hP : 0 ≤ P) (hM : P ≤ M • (1:Space α r)) :
    0 ≤ K a P ∧ K a P ≤ M • (1:Space α r) := by
  have h := H.pos a ha hb
  exact ⟨by simpa using h hP, by simpa [H.unit a ha hb] using h hM⟩

lemma loss_sum {a M : ℝ} {P : Space α r}
    (A : Attempt m K Good a M P) (ha : 1/4 ≤ a) (hM : 0 ≤ M) (hP : 0 ≤ K a P)
    (hq : ∀ i, 0 ≤ K (A.t i) (A.Q i)) (t : ℕ) :
    (A.raw - A.kept) +
      (∑ i, (rate m t (A.t i) • K (A.t i) (A.Q i) +
        ((1/2:ℝ)^t * A.cap i) • (1:Space α r))) ≤
    rate m (t+1) a • K a P + ((1/2:ℝ)^(t+1)*M) • (1:Space α r) := by
  let D i := K (A.t i) (A.Q i)
  have hsum : ∑ i, D i ≤ K a P :=
    (le_add_of_nonneg_left (A.kept_nonneg.trans A.kept_le)).trans A.conserve.le
  have hflow : (∑ i, rate m t (A.t i) • D i) ≤
      rate m t a • K a P + (8:ℝ) • (delay m • K a P) := by
    refine le_trans ?_ (add_le_add (smul_le_smul_of_nonneg_left hsum (nonneg_rate m t ha))
      (smul_le_smul_of_nonneg_left (delay_bound A hP hq) (by norm_num : (0:ℝ) ≤ 8)))
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [smul_smul, ← add_smul]
    have e : rate m t (A.t i) = rate m t a + 8 * (A.t i - a) := by unfold rate; ring
    rw [e]
  have hd := Tree.attempt_decay hM A.cap A.cap_zero A.cap_succ
  have hcap : ∑ i, ((1/2:ℝ)^t * A.cap i) • (1:Space α r) ≤
      ((1/2:ℝ)^(t+1)*M) • (1:Space α r) := by
    rw [← Finset.sum_smul, ← Finset.mul_sum, pow_succ, mul_assoc]
    exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity))
      (fun _ => Matrix.PosDef.one.posSemidef.nonneg)
  rw [Finset.sum_add_distrib, ← add_assoc]
  refine add_le_add ((add_le_add A.sync hflow).trans ?_) hcap
  rw [smul_smul, ← add_smul, ← add_smul]
  unfold rate syncLoss
  rw [Nat.cast_succ]
  exact le_of_eq (by congr 1; ring)

/-- Existence of a common finite family of successes. Neither the recursion
nor its stopping choices depend on any given output word or direction. -/
theorem assemble (H : Setup m K Good) (t : ℕ)
    {a M : ℝ} {P : Space α r} (ha : 1/4 ≤ a) (hb : a < 1/2)
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hu : P ≤ M • (1:Space α r)) :
    ∃ X Y, Family Good X Y ∧ Y ≤ X ∧ X ≤ K a P ∧
      K a P - Y ≤ rate m t a • K a P + ((1/2:ℝ)^t*M) • (1:Space α r) := by
  induction t generalizing a M P with
  | zero =>
    obtain ⟨hp, hc⟩ := propagate H ha hb hP hu
    refine ⟨0,0,Family.zero,le_rfl,hp,?_⟩
    rw [sub_zero, pow_zero, one_mul]
    exact hc.trans (le_add_of_nonneg_left (smul_nonneg (nonneg_rate m 0 ha) hp))
  | succ t ih =>
    obtain ⟨hp, hc⟩ := propagate H ha hb hP hu
    by_cases live : a < 3/8
    · obtain ⟨A⟩ := H.build ha live hM hP hu
      choose x y hf he hu' hcost using fun i =>
        ih (ha.trans (A.time_lo i)) (A.time_hi i) (A.cap_nonneg i)
          (A.Q_nonneg i) (A.Q_cap i)
      have hq (i) := (propagate H (ha.trans (A.time_lo i)) (A.time_hi i)
        (A.Q_nonneg i) (A.Q_cap i)).1
      refine ⟨A.raw + ∑ i, x i, A.kept + ∑ i, y i,
        (Family.one A.good).add (family_sum _ x y hf),
        add_le_add A.kept_le (Finset.sum_le_sum fun i _ => he i),
        (add_le_add le_rfl (Finset.sum_le_sum fun i _ => hu' i)).trans A.conserve.le,
        ?_⟩
      refine le_trans ?_ (loss_sum A ha hM hp hq t)
      refine le_trans ?_ (add_le_add le_rfl (Finset.sum_le_sum fun i _ => hcost i))
      rw [Finset.sum_sub_distrib, ← A.conserve]
      exact le_of_eq (by abel)
    · refine ⟨0,0,Family.zero,le_rfl,hp,?_⟩
      have hr : 1 ≤ rate m (t+1) a := by
        unfold rate
        refine le_trans (show 1 ≤ 8 * (a-1/4) by linarith) ?_
        exact le_add_of_nonneg_right (by unfold delay syncLoss; positivity)
      rw [sub_zero]
      have hI : (0:Space α r) ≤ 1 := fun _ => Matrix.PosDef.one.posSemidef.nonneg
      exact (le_smul_of_one_le_left hp hr).trans
        (le_add_of_nonneg_right (smul_nonneg (by positivity) hI))

lemma rate_final (m : ℕ) :
    rate m ((2^m:ℕ)/4096) (1/4) ≤ 1/64 := by
  have ht : (((2^m:ℕ)/4096 : ℕ) : ℝ) * 4096 ≤ (2:ℝ)^m := by
    exact_mod_cast Nat.div_mul_le_self (2^m) 4096
  have he : Real.exp (-32 * 2^m) ≤ 1 / (2 : ℝ)^m := by
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity)
      (by linarith [Real.add_one_le_exp (32 * 2^m), show (0:ℝ) ≤ 2^m by positivity])
  unfold rate delay syncLoss
  rw [sub_self, mul_zero, zero_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
    (Nat.cast_nonneg ((2^m:ℕ)/4096) : (0:ℝ) ≤ _)).trans ?_
  field_simp
  linarith

theorem relative (H : Setup m K Good) (P : Space α r) (hp : 0 ≤ P) (hu : P ≤ 1) :
    ∃ X Y, Family Good X Y ∧ Y ≤ X ∧ X ≤ K (1/4) P ∧
      K (1/4) P - Y ≤ (1/64:ℝ) • K (1/4) P +
        ((1/2:ℝ)^((2^m:ℕ)/4096)) • (1:Space α r) := by
  have hn : 0 ≤ K (1/4) P := by simpa using H.pos (1/4) le_rfl (by norm_num) hp
  obtain ⟨X,Y,hf,hle,hp',he⟩ := assemble H ((2^m:ℕ)/4096)
      (a:=1/4) (M:=1) le_rfl (by norm_num) (by norm_num) hp (by rwa [one_smul])
  rw [mul_one] at he
  exact ⟨X,Y,hf,hle,hp',he.trans (add_le_add
    (smul_le_smul_of_nonneg_right (rate_final m) hn) le_rfl)⟩

open Switch

def nextTime (m : ℕ) : ℝ := 1/2 + Scales.k m 1
def firstCost (m : ℕ) (B : ℝ) := Real.exp (-Iteration.exponent m B 0)

variable [sys : System]
variable {n : ℕ}

def Ready (m : ℕ) (B : ℝ) (X Y : Space (W n) r) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (F : W n → Matrix J r ℝ), gram F = Y ∧
    tail (1/2) (nextTime m) (Scales.P m B 1) F ≤
      firstCost m B • Kmat (1/2) (nextTime m) X

omit [DecidableEq r] [Fintype r] in
lemma family_ready {X Y : Space (W n) r} {B : ℝ}
    (H : Family (Synced m) X Y)
    (single : ∀ U V : Space (W n) r, Synced m U V → Ready m B U V) :
    Ready m B X Y := by
  induction H with
  | zero =>
    refine ⟨Empty, inferInstance, 0, ?_, ?_⟩
    · ext; simp [gram, Matrix.mul_apply]
    · intro z
      have he : gram (0 : W n → Matrix Empty r ℝ) = 0 := by
        ext; simp [gram, Matrix.mul_apply]
      rw [tail, he]
      have hf : gram (cut (1/2) (nextTime m) (Scales.P m B 1)
          (0 : W n → Matrix Empty r ℝ)) = 0 := by
        ext; simp [gram, Matrix.mul_apply]
      rw [hf]
      simp [Kmat]
  | one h => exact single _ _ h
  | add _ _ ih ig =>
    obtain ⟨J,j,F,rfl,hf⟩ := ih
    obtain ⟨L,l,G,rfl,hg⟩ := ig
    refine ⟨J ⊕ L, inferInstance, stack F G, gram_stack _ _, ?_⟩
    rw [tail_stack, Kmat_add, smul_add]
    exact add_le_add hf hg

def switched (m n : ℕ) (r : Type) [Fintype r] [DecidableEq r] :=
  Setup (α := W n) (r:=r) m (fun a => Klinear a (1/2)) (Synced m)

theorem from_setup (m : ℕ) (B : ℝ) (S : switched m n r)
    (single : ∀ U V : Space (W n) r, Synced m U V → Ready m B U V)
    (A : W n → Matrix r r ℝ) (ha : 0 ≤ A) (hu : A ≤ 1) :
    ∃ (J : Type) (_ : Fintype J) (F : W n → Matrix J r ℝ),
      gram F ≤ Kmat (1/4) (1/2) A ∧
      Kmat (1/4) (1/2) A - gram F ≤ (1/64:ℝ) • Kmat (1/4) (1/2) A +
        ((1/2:ℝ)^((2^m:ℕ)/4096)) • (1:Space (W n) r) ∧
      tail (1/2) (1/2 + Scales.k m 1) (Scales.P m B 1) F ≤
        Real.exp (-Iteration.exponent m B 0) •
          Kmat (1/2) (1/2 + Scales.k m 1) (Kmat (1/4) (1/2) A) := by
  obtain ⟨X,Y,hf,h₁,h₂,h₃⟩ := relative S A ha hu
  obtain ⟨J,j,F,rfl,ht⟩ := family_ready hf single
  have htime : 1/2 < nextTime m := lt_add_of_pos_right _ (Scales.kpos m 1)
  exact ⟨J,j,F,h₁.trans h₂,h₃,ht.trans (smul_le_smul_of_nonneg_left
    (Kmat_mono (by norm_num) htime.le (by linarith) h₂) (Real.exp_pos _).le)⟩

omit [DecidableEq r] in
/-- The last cut of each success has enough duration to pay for the
first polar correction. -/
lemma synced_ready (m : ℕ) (B : ℝ) (hB : 20*2048*Real.exp 10 ≤ B)
    (X Y : Space (W n) r) (H : Synced m X Y) : Ready m B X Y := by
  obtain ⟨J,j,V,b,hlen,hb,rfl,rfl⟩ := H
  have ht : 1/2 < nextTime m := lt_add_of_pos_right _ (Scales.kpos m 1)
  have ha : b < 1/2 := by linarith
  have hlow : 20*2048*Real.exp 10*2^m ≤ Scales.P m B 0 := by
    have e0 : Scales.P m B 0 = B * 2^m := by
      unfold Scales.P Scales.cut
      rw [Scales.rate, Scales.k]
      ring
    rw [e0]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  have hnn : 0 ≤ Scales.P m B 0 := (show 0 ≤ 20*2048*Real.exp 10*2^m by positivity).trans hlow
  refine ⟨Switch.R n × J, inferInstance, _, rfl, ?_⟩
  intro z
  have hu : Scales.k m 1 * (1 / Scales.k m 0 + 4) =
      (nextTime m - 1/2)*(1/Scales.k m 0 + 4) := by
    unfold nextTime
    rw [add_sub_cancel_left]
  have hhi : (1+8*Scales.e m 0) * (Scales.k m 1 * (1 / Scales.k m 0 + 4)) *
      Scales.P m B 0 ≤ Scales.P m B 1 :=
    (Scales.cut_step (Scales.k m) (Scales.e m) _ 0 (Scales.kpos m 0)).symm.le
  have h := Switch.transfer hb ha ht (Scales.kpos m 0) hlen hu (Scales.epos m 0)
    (Scales.e_bound m 0 (Nat.zero_le _)) hnn hlow hhi V z
  unfold firstCost Iteration.exponent
  rw [neg_mul, neg_mul] at h
  exact h

theorem conditioned_start (m : ℕ)
    (B : ℝ) (hB : 20*2048*Real.exp 10 ≤ B)
    (build : ∀ {a M : ℝ} {P : Space (W n) r}, 1/4 ≤ a → a < 3/8 → 0 ≤ M →
      0 ≤ P → P ≤ M • (1:Space (W n) r) →
        Nonempty (Attempt m (fun a => Klinear a (1/2)) (Synced m) a M P))
    (A : W n → Matrix r r ℝ) (ha : 0 ≤ A) (hu : A ≤ 1) :
    ∃ (J : Type) (_ : Fintype J) (F : W n → Matrix J r ℝ),
      gram F ≤ Kmat (1/4) (1/2) A ∧
      Kmat (1/4) (1/2) A - gram F ≤ (1/64:ℝ) • Kmat (1/4) (1/2) A +
        ((1/2:ℝ)^((2^m:ℕ)/4096)) • (1:Space (W n) r) ∧
      tail (1/2) (1/2 + Scales.k m 1) (Scales.P m B 1) F ≤
        Real.exp (-Iteration.exponent m B 0) •
          Kmat (1/2) (1/2 + Scales.k m 1) (Kmat (1/4) (1/2) A) := by
  refine from_setup m B ?_ (synced_ready m B hB) A ha hu
  refine ⟨?_,?_,build⟩
  · intro a h h' X Y he
    exact Kmat_mono (by linarith) h'.le (by norm_num) he
  · intro a _ _
    exact Kmat_constant _ _ (1:Matrix r r ℝ)

theorem start {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (m : ℕ)
    (B : ℝ) (hB : 20*2048*Real.exp 10 ≤ B)
    (A : W n → Matrix r r ℝ) (ha : 0 ≤ A) (hu : A ≤ 1) :
    ∃ (J : Type) (_ : Fintype J) (F : W n → Matrix J r ℝ),
      gram F ≤ Kmat (1/4) (1/2) A ∧
      Kmat (1/4) (1/2) A - gram F ≤ (1/64:ℝ) • Kmat (1/4) (1/2) A +
        ((1/2:ℝ)^((2^m:ℕ)/4096)) • (1:Space (W n) r) ∧
      tail (1/2) (1/2 + Scales.k m 1) (Scales.P m B 1) F ≤
        Real.exp (-Iteration.exponent m B 0) •
          Kmat (1/2) (1/2 + Scales.k m 1) (Kmat (1/4) (1/2) A) := by
  refine conditioned_start m B hB ?_ A ha hu
  intro a M P h1 h2 h3 h4 h5
  exact SmoothLift.Attempt.build Switch.transfer m h1 h2 h3 h4 h5

end SmoothLift.Branch
