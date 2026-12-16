/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Reliability
public import Lifting.AM.Bounded.Family

/-!
# Initial orientations for bounded multiplicity

An Alice-active candidate is possible on a split if some subset of
Alice's side activates it. This is an increasing event. A low noisy
probability for this event implies that the candidate is very rarely
active under the subcube distribution. The same argument for Bob
controls the opposite error.
-/

@[expose] public section

noncomputable section
namespace UAM.Bounded
open Finset
open scoped Classical
variable {n b : ℕ} {I : Type} {τ : ℝ}

def possible (A : W n → I → Prop) (i : I) (D : W n) : Prop :=
  ∃ x, fits x D ∧ A x i

def initOrientation (A : W n → I → Prop) (i : I) : W n → ℝ :=
  indicatorW (possible A i)

lemma initOrientation_bound (A : W n → I → Prop) (i : I) (E : W n) :
    0 ≤ initOrientation A i E ∧ initOrientation A i E ≤ 1 := by
  unfold initOrientation indicatorW
  split <;> norm_num

private lemma initial_bias_power (hb : 1 ≤ b) (_hτ : 0 ≤ τ)
    (hu : τ ≤ 1/(10000*(b:ℝ))) : 1/2 ≤ (1-τ)^(1000*b) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hx := (le_div_iff₀ (by positivity : (0:ℝ) < 10000*(b:ℝ))).mp hu
  have hu' : τ ≤ 1 := by nlinarith
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -τ) _)
  push_cast
  linarith

private def rare (A : W n → I → Prop) (τ : ℝ) (D : W n) (i : I) (X : W n) : ℝ :=
  if smooth τ D (initOrientation A i) < 0.99 then initOrientation A i (gate D X) else 0

private lemma rare_nonneg (A : W n → I → Prop) (τ : ℝ) (D : W n) (i : I) (X : W n) :
    0 ≤ rare A τ D i X := by
  unfold rare
  split
  · exact (initOrientation_bound _ _ _).1
  · exact le_rfl

private lemma rare_avg (A : W n → I → Prop) (D : W n) (i : I)
    (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hu : τ ≤ 1/(10000*(b:ℝ))) :
    avg (rare A τ D i) ≤ (1/10000:ℝ)^b := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hu' : τ ≤ 1 := hu.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  by_cases h : smooth τ D (initOrientation A i) < 0.99
  · have hmono : ∀ X Y : W n, fits X Y → possible A i X → possible A i Y := by
      rintro X Y hXY ⟨x,hx,hi⟩
      exact ⟨x, fun t ht => hXY t (hx t ht), hi⟩
    have hn := (smooth_bound hτ hu' D _ (initOrientation_bound A i)).1
    rw [show rare A τ D i = (fun X => initOrientation A i (gate D X)) by
      funext X; simp only [rare, ite_eq_left h]]
    refine (increasing_bias (1000*b) (by omega) τ hτ hu'
      (initial_bias_power hb hτ hu) _ hmono D).trans ?_
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    refine (pow_le_pow_left₀ hn h.le _).trans ?_
    rw [show 1000 = 100 * 10 by decide, pow_mul]
    refine (pow_le_pow_left₀ (by norm_num : 0 ≤ (0.99:ℝ)^100)
      (by norm_num : (0.99:ℝ)^100 ≤ 3/8) 10).trans ?_
    norm_num
  · rw [show rare A τ D i = (fun _ => 0) by funext X; simp [rare,h], avg_const]
    positivity

variable [Fintype I]

private def failures (A : W n → I → Prop) (τ : ℝ) (D X : W n) : ℝ :=
  ∑ i, rare A τ D i X

private lemma failures_nonneg (A : W n → I → Prop) (τ : ℝ) (D X : W n) :
    0 ≤ failures A τ D X :=
  sum_nonneg fun i _ => rare_nonneg A τ D i X

private lemma failures_lb (A : W n → I → Prop) (D X : W n) (i : I)
    (hi : A (gate D X) i) (h : smooth τ D (initOrientation A i) < 0.99) :
    1 ≤ failures A τ D X := by
  have he : possible A i (gate D X) := ⟨_, fun _ h => h, hi⟩
  have he' : rare A τ D i X = 1 := by
    rw [rare, ite_eq_left h]
    simp [initOrientation, indicatorW, he]
  exact he'.symm.le.trans
    (single_le_sum (f := fun i => rare A τ D i X)
      (fun i _ => rare_nonneg A τ D i X) (mem_univ _))

private lemma failures_avg (A : W n → I → Prop) (D : W n)
    (hb : 1 ≤ b) (hcard : Fintype.card I ≤ 2^b)
    (hτ : 0 ≤ τ) (hu : τ ≤ 1/(10000*(b:ℝ))) :
    avg (failures A τ D) ≤ 1/5000 := by
  unfold failures
  simp only [avg_sum]
  calc
    _ ≤ ∑ _i : I, (1/10000:ℝ)^b :=
      sum_le_sum fun i _ => rare_avg A D i hb hτ hu
    _ = (Fintype.card I : ℝ) * (1/10000:ℝ)^b := by simp
    _ ≤ (2:ℝ)^b * (1/10000:ℝ)^b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ 1/5000 := by
      rw [← mul_pow]
      refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb).trans ?_
      norm_num

omit [Fintype I] in
private lemma initial_dual (A B : W n → I → Prop)
    (hex : ∀ x y, apart x y → ∀ i, A x i → B y i → False)
    (D : W n) (hτ : 0 ≤ τ) (hu : τ ≤ 1) (i : I) :
    smooth τ D (initOrientation A i) ≤ 1 - smooth τ (rev D) (initOrientation B i) := by
  rw [smooth_rev, ← smooth_const τ D 1, ← smooth_sub]
  apply smooth_mono hτ hu
  intro E
  by_cases ha : possible A i E
  · have hn : ¬possible B i (rev E) := by
      obtain ⟨x,hx,ha⟩ := ha
      rintro ⟨y,hy,hb⟩
      apply hex x y _ i ha hb
      intro t ht
      cases ht' : y t
      · rfl
      · simpa [rev,hx t ht] using hy t ht'
    simp [initOrientation,indicatorW,ha,hn]
  · have hle := (initOrientation_bound B i (rev E)).2
    simpa [initOrientation,indicatorW,ha] using sub_nonneg.mpr hle

variable {c k : ℕ}

/-- Orient each candidate toward Alice if its labels can be simultaneously
active somewhere on her side of the auxiliary split. -/
def initChi (C : Family n c k) (r : ℕ) : Cand c r → W n → ℝ :=
  initOrientation (fun x S => active (C.A x) S)

lemma initChi_bound (C : Family n c k) (r : ℕ) (S : Cand c r) (E : W n) :
    0 ≤ initChi C r S E ∧ initChi C r S E ≤ 1 :=
  initOrientation_bound _ _ _

private lemma active_exclusion (C : Family n c k) {r : ℕ} (hr : k < r)
    (x y : W n) (hd : apart x y) (S : Cand c r)
    (ha : active (C.A x) S) (hb : active (C.B y) S) : False := by
  have hsub : S.val ⊆ univ.filter (fun i => C.A x i = true ∧ C.B y i = true) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ i, ha i hi, hb i hi⟩
  have h := (card_le_card hsub).trans (C.bound x y hd)
  rw [S.property] at h
  exact hr.not_ge h

/-- At sizes above the multiplicity, every split gives accurate initial
orientations with high probability over its random inputs. -/
theorem initial (C : Family n c k) {r : ℕ} {τ : ℝ}
    (hr : k < r) (hτ : 0 < τ) (hu : τ ≤ 1/(10000*((r:ℝ)*((c:ℝ)+1)))) (D : W n) :
    avg (fun X => avg (fun Y => if Accurate C τ (initChi C r) D (gate D X) (gate (rev D) Y)
      then (0:ℝ) else 1)) ≤ 1/1000 := by
  let A : W n → Cand c r → Prop := fun x S => active (C.A x) S
  let B : W n → Cand c r → Prop := fun y S => active (C.B y) S
  have hb : 1 ≤ r * (c+1) := Nat.mul_pos (by omega) (by omega)
  have hhu : τ ≤ 1/(10000*↑(r*(c+1) : ℕ)) := by push_cast; exact hu
  have hu' : τ ≤ 1 := by
    have hb' : (1:ℝ) ≤ ↑(r*(c+1) : ℕ) := by exact_mod_cast hb
    exact hhu.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hp (X Y : W n) :
      (if Accurate C τ (initChi C r) D (gate D X) (gate (rev D) Y) then (0:ℝ) else 1)
        ≤ failures A τ D X + failures B τ (rev D) Y := by
    have hX := failures_nonneg A τ D X
    have hY := failures_nonneg B τ (rev D) Y
    split
    · exact add_nonneg hX hY
    · rename_i h
      by_contra! hh
      apply h
      constructor
      · intro S ha
        by_contra! hlt
        linarith [failures_lb A D X S ha hlt]
      · intro S hb
        have he : smooth τ D (initChi C r S) ≤ 1 - smooth τ (rev D) (initOrientation B S) :=
          initial_dual A B (active_exclusion C hr) D hτ.le hu' S
        by_contra! hlt
        have hlt' : smooth τ (rev D) (initOrientation B S) < 0.99 := by linarith
        linarith [failures_lb B (rev D) Y S hb hlt']
  refine (avg_mono fun X => avg_mono fun Y => hp X Y).trans ?_
  simp only [avg_add, avg_const]
  linarith [failures_avg A D hb (cand_card c r) hτ.le hhu,
    failures_avg B (rev D) hb (cand_card c r) hτ.le hhu]

end UAM.Bounded
