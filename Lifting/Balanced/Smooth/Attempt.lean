module

public import Lifting.Balanced.Smooth.Branch
public import Lifting.Balanced.Smooth.Switch
public import Lifting.Balanced.Smooth.SwitchOps
public import Lifting.Balanced.Smooth.SwitchGram
public import Lifting.Balanced.Smooth.Tower
public import Lifting.Balanced.Smooth.Polar

@[expose] public section

/-!
# A single sequence of increasing cuts

The first frame is the square root of the input and the first cut has no
flags. Each further cut incurs a cost exponentially small in the square
root of the interval index on the dyadic scale. Every discarded matrix is
recorded at the time of its birth, so that the stopping argument can be
applied to the actual children.
-/

namespace SmoothLift.Attempt
set_option linter.concreteInstances false
open SmoothLift.Scales SmoothLift.Switch Matrix Finset
open scoped MatrixOrder
noncomputable section

/-- Time just before step j, starting from time a. -/
def start (m : ℕ) (a : ℝ) (j : ℕ) := a + ∑ i ∈ range j, h m i

@[simp] theorem start_zero (m : ℕ) (a : ℝ) : start m a 0 = a := by simp [start]

theorem start_step (m : ℕ) (a : ℝ) (j : ℕ) :
    start m a (j+1) = start m a j + h m j := by
  rw [start, sum_range_succ, ← add_assoc]
  rfl

theorem start_len (m : ℕ) (a : ℝ) (j : ℕ) :
    start m a (j+1) - start m a j = h m j := by rw [start_step, add_sub_cancel_left]

theorem start_incr (m : ℕ) (a : ℝ) (j : ℕ) : start m a j < start m a (j+1) := by
  rw [start_step]
  exact lt_add_of_pos_right _ (hpos _ _)

theorem start_ge (m : ℕ) (a : ℝ) (j : ℕ) : a ≤ start m a j :=
  le_add_of_nonneg_right (sum_nonneg fun i _ => (hpos m i).le)

theorem start_lt (m : ℕ) (a : ℝ) (j : ℕ) (hj : j ≤ m+1) : start m a j < a+1/16 := by
  unfold start
  exact add_lt_add_right (lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => (hpos m i).le))
    (first_time m)) _

theorem start_sync (m : ℕ) {a : ℝ} (ha : 1/4 ≤ a) (ha' : a < 3/8) :
    1/16 ≤ 1/2 - start m a (m+1) ∧ 1/2 - start m a (m+1) ≤ 1/4 := by
  constructor
  · linarith [start_lt m a (m+1) le_rfl]
  · linarith [start_ge m a (m+1)]

def limFlags (m : ℕ) (j : ℕ) : ℝ := if j = 0 then 0 else L m j

theorem flags_le (m i : ℕ) (hi : i ≤ m) : limFlags m i ≤ L m i := by
  unfold limFlags
  split
  · exact le_trans (by positivity) (L_bounds m i hi).1
  · exact le_rfl

def syncBound (m : ℕ) : ℝ := 20 * 2048 * Real.exp 10 * 2^m

variable [sys : System]
variable {n : ℕ} {r J : Type} [Fintype r] [DecidableEq r] [Fintype J]

omit [DecidableEq r] [Fintype r] in
lemma cut_zero (a b : ℝ) (F : W n → Matrix J r ℝ) (z : W n) :
    Switch.gram (Switch.cut a b 0 F) z = (Kmat a b F z)ᴴ * Kmat a b F z := by
  have le0 {j : R n} (h : Switch.count j ≤ 0) : j = fun _ => none := by
    funext i
    have hi : flag (j i) ≤ 0 :=
      (single_le_sum (f := fun k => flag (j k)) (fun k _ => by
        change 0 ≤ flag (j k); cases hh : j k <;> norm_num [flag]) (mem_univ i)).trans h
    cases he : j i with
    | none => rfl
    | some x => norm_num [he, flag] at hi
  ext i k
  simp only [Switch.gram, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ => none)]
  · simp [Switch.cut, Switch.count, flag, prob, weight, coeff, Switch.row,
      Kmat, Matrix.sum_apply]
  · intro j _ hj
    have hj' : ¬ Switch.count j ≤ 0 := fun hh => hj (le0 hh)
    simp [Switch.cut, hj']
  · simp

def root (U : W n → Matrix r r ℝ) (x : W n) := CFC.sqrt (U x)

omit [DecidableEq r] [Fintype r] in
lemma gram_nonneg (F : W n → Matrix J r ℝ) : 0 ≤ Switch.gram F :=
  fun x => (posSemidef_conjTranspose_mul_self (F x)).nonneg

lemma gram_root {U : W n → Matrix r r ℝ} (hp : 0 ≤ U) : Switch.gram (root U) = U := by
  funext x
  unfold Switch.gram root
  rw [(CFC.sqrt_nonneg (U x)).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ (hp x)]

structure Block (n : ℕ) (r : Type) where
  J : Type
  [fin : Fintype J]
  mat : W n → Matrix J r ℝ

attribute [instance] Block.fin

def blocks (m : ℕ) (a : ℝ) (P : Branch.Space (W n) r) : ℕ → Block n r
  | 0 => { J := r, mat := root P }
  | i+1 =>
    let V := blocks m a P i
    { J := R n × V.J, mat := Switch.cut (start m a i) (start m a (i+1)) (limFlags m i) V.mat }

def energy (m : ℕ) (a : ℝ) (P : Branch.Space (W n) r) (i : ℕ) :=
  gram (blocks m a P i).mat

def child (m : ℕ) (a : ℝ) (P : Branch.Space (W n) r) (i : ℕ) :=
  tail (start m a i) (start m a (i+1)) (limFlags m i) (blocks m a P i).mat

def cap (M : ℝ) : ℕ → ℝ
  | 0 => M / 4
  | i+1 => Tree.discard i * M

variable {m : ℕ} {a M : ℝ} {P : Branch.Space (W n) r}

lemma child_eq (m : ℕ) (a : ℝ) (P : Branch.Space (W n) r) (i : ℕ) :
    child m a P i =
    Kmat (start m a i) (start m a (i+1)) (energy m a P i) - energy m a P (i+1) := rfl

omit sys in
lemma start_pos (ha : 1/4 ≤ a) (m : ℕ) (i : ℕ) : 0 < start m a i :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (ha.trans (start_ge m a i))

lemma child_nonneg (ha : 1/4 ≤ a) (m : ℕ) (P : Branch.Space (W n) r) (i : ℕ) :
    0 ≤ child m a P i :=
  fun z => tail_nonneg (start_pos ha m i).le (start_incr m a i).le
    (start_pos ha m (i+1)) _ _ z

lemma energy_le (ha : 1/4 ≤ a) (hp : 0 ≤ P) (m i : ℕ) :
    energy m a P i ≤ Kmat a (start m a i) P := by
  induction i with
  | zero =>
    rw [start_zero, Kmat_self _ (by linarith)]
    exact (gram_root hp).le
  | succ i ih =>
    have h1 := child_nonneg ha m P i
    rw [child_eq] at h1
    have h2 := Kmat_mono (start_pos ha m i).le (start_incr m a i).le
      (start_pos ha m (i+1)) ih
    rw [tower_Kmat _ _ _ (start_pos ha m i)] at h2
    exact (sub_nonneg.mp h1).trans h2

lemma child_zero (ha : 1/4 ≤ a) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (hu : P ≤ M • (1 : Branch.Space (W n) r)) (m : ℕ) :
    child m a P 0 ≤ (M / 4) • (1 : Branch.Space (W n) r) := by
  intro z
  change Kmat (start m a 0) (start m a 1) (gram (root P)) z -
    gram (Switch.cut (start m a 0) (start m a 1) 0 (root P)) z ≤ _
  rw [gram_root hp, cut_zero]
  exact (Polar.first_variance _ (Kmat_nonneg (start_pos ha m 0).le
    (start_incr m a 0).le (start_pos ha m 1) z) (Kmat_prob _ _ z) P hp hm hu).2.2

omit [DecidableEq r] [Fintype r] in
lemma scale_le {D E : ℝ} {U V : Branch.Space (W n) r}
    (hu : 0 ≤ U) (h : U ≤ V) (hd : 0 ≤ D) (hde : D ≤ E) :
    D • U ≤ E • V := by
  intro z
  change D • U z ≤ E • V z
  refine le_trans (b := D • V z) ?_ ?_
  · rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp (h z)).smul hd
  · rw [Matrix.le_iff, ← sub_smul]
    exact (hu.trans h z).posSemidef.smul (sub_nonneg.mpr hde)

lemma telescope (hp : 0 ≤ P) (ha : 1/4 ≤ a) (m l : ℕ) :
    Kmat (start m a l) (1/2) (energy m a P l) +
    ∑ i : Fin l, Kmat (start m a (i.val+1)) (1/2) (child m a P i.val) =
      Kmat a (1/2) P := by
  induction l with
  | zero =>
    simp only [start_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact congrArg (Kmat a (1/2)) (gram_root (U := P) hp)
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    have e (i:Fin l) : i.castSucc.val = i.val := rfl
    simp only [e, Fin.val_last]
    rw [child_eq m a P l, Kmat_sub, tower_Kmat _ _ _ (start_pos ha m (l+1)), ← ih]
    abel

omit sys in
lemma time_hi (ha' : a < 3/8) (m : ℕ) (i : ℕ) (hi : i ≤ m+1) :
    start m a i < 1/2 := by linarith [start_lt m a i hi]

variable (transfer : ∀ {J : Type} [Fintype J] {a b c h ε u L L' P : ℝ},
    1/4 ≤ a → a < b → b < c → 0 < h → h ≤ b-a → u = (c-b)*(1/h+4) →
    0 < ε → ε ≤ 1/8 → 0 ≤ P → L ≤ P → (1+8*ε)*u*P ≤ L' →
    ∀ (F : W n → Matrix J r ℝ) (z : W n),
    tail b c L' (Switch.cut a b L F) z ≤
      Real.exp (-(ε^2)*P*min 1 u) • Kmat b c (Kmat a b (gram F)) z)
include transfer

lemma next_loss (hp : 0 ≤ P) (ha : 1/4 ≤ a) {i : ℕ} (hi : i ≤ m)
    {c ε L' D : ℝ} (hc : start m a (i+1) < c) (he : 0 < ε) (he' : ε ≤ 1/8)
    (hl : (1+8*ε)*((c-start m a (i+1))*(1/h m i+4))*L m i ≤ L')
    (hd : Real.exp (-(ε^2)*L m i*min 1 ((c-start m a (i+1))*(1/h m i+4))) ≤ D) :
    tail (start m a (i+1)) c L' (blocks m a P (i+1)).mat ≤ D • Kmat a c P := by
  have ht := start_pos ha m (i+1)
  have ht' := ht.trans hc
  have hs := start_pos ha m i
  have hi' := start_incr m a i
  have hu := Kmat_mono ht.le hc.le ht'
    (Kmat_mono hs.le hi'.le ht (energy_le ha hp m i))
  rw [tower_Kmat a _ _ hs, tower_Kmat a _ _ ht] at hu
  have hn := Kmat_mono ht.le hc.le ht' (Kmat_mono hs.le hi'.le ht
    (gram_nonneg (blocks m a P i).mat))
  have h0 : Kmat (start m a (i+1)) c
      (Kmat (start m a i) (start m a (i+1)) (0 : Branch.Space (W n) r)) = 0 := by
    change (Klinear (start m a (i+1)) c) ((Klinear (start m a i) (start m a (i+1))) (0 : Branch.Space (W n) r)) = 0
    rw [map_zero, map_zero]
  rw [h0] at hn
  refine le_trans ?_ (scale_le hn hu (Real.exp_pos _).le hd)
  intro z
  exact transfer (ha.trans (start_ge _ _ _)) hi' hc (hpos m i) (start_len m a i).symm.le
    rfl he he' (le_trans (by positivity) (L_bounds m i hi).1)
    (flags_le m i hi) hl (blocks m a P i).mat z

lemma child_succ (hp : 0 ≤ P) (ha : 1/4 ≤ a) {i : ℕ} (hi : i ≤ m) :
    child m a P (i+1) ≤ Tree.discard i • Kmat a (start m a (i+2)) P := by
  apply next_loss transfer hp ha hi (start_incr m a (i+1)) (eps_bounds i).1 (eps_bounds i).2
  · rw [start_len, limFlags, ite_eq_right (Nat.succ_ne_zero i)]
    exact (cut_step (h m) eps _ i (hpos m i)).symm.le
  · rw [start_len]
    apply Real.exp_le_exp.mpr
    change _ ≤ -32 * q^i
    linarith only [first_exponent m i hi]

theorem build (m : ℕ) {a M : ℝ} {P : Branch.Space (W n) r}
    (ha : 1/4 ≤ a) (ha' : a < 3/8) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (hu : P ≤ M • (1 : Branch.Space (W n) r)) :
    Nonempty (Branch.Attempt m (fun a => Klinear a (1/2)) (Branch.Synced m) a M P) := by
  let b := start m a (m+1)
  let F := (blocks m a P (m+1)).mat
  have hb : b < 1/2 := time_hi ha' _ _ le_rfl
  have hb' : 1/4 ≤ b := ha.trans (start_ge _ _ _)
  obtain ⟨hl, hm'⟩ := start_sync m ha ha'
  have hsync := synchronize m _ hl hm'
  refine ⟨{
    t := fun i => start m a (i.val+1)
    Q := fun i => child m a P i.val
    cap := fun i => cap M i.val
    raw := Kmat b (1/2) (gram F)
    kept := gram (Switch.cut b (1/2) (syncBound m) F)
    time_lo := fun i => start_ge _ _ _
    time_hi := fun i => time_hi ha' _ _ i.isLt
    time_zero := ?_
    time_succ := ?_
    cap_nonneg := ?_
    Q_nonneg := fun i => child_nonneg ha _ _ _
    Q_cap := ?_
    cap_zero := le_rfl
    cap_succ := fun _ => le_rfl
    mass_succ := ?_
    conserve := telescope hp ha _ _
    good := ⟨_, inferInstance, F, b, hl, hb', rfl, rfl⟩
    kept_nonneg := gram_nonneg _
    kept_le := ?_
    sync := ?_
  }⟩
  · change start m a (0+1) - a ≤ _
    rw [start_step, start_zero, add_sub_cancel_left, h, pow_zero]
  · intro i
    change start m a (i.val+2) - a ≤ _
    rw [start, add_sub_cancel_left]
    exact child_time _ _
  · intro i
    cases i.val with
    | zero => exact div_nonneg hm (by norm_num)
    | succ j => exact mul_nonneg (Real.exp_pos _).le hm
  · intro i
    rcases i with ⟨i, hi⟩
    change child m a P i ≤ cap M i • _
    cases i with
    | zero => exact child_zero ha hm hp hu _
    | succ i =>
      refine (child_succ transfer hp ha (show i ≤ m by omega)).trans ?_
      have hu' := Kmat_mono (show 0 ≤ a by linarith) (start_ge m a (i+2))
        (start_pos ha m (i+2)) hu
      rw [Kmat_smul, show Kmat a (start m a (i+2)) (1 : Branch.Space (W n) r) = 1
        from Kmat_constant _ _ _] at hu'
      have h' := smul_le_smul_of_nonneg_left hu'
        (show 0 ≤ Tree.discard i from (Real.exp_pos _).le)
      rw [smul_smul] at h'
      exact h'
  · intro i
    have hg := start_pos ha m (i.val+2)
    have h' := Kmat_mono hg.le (time_hi ha' m _ (show i.val+2 ≤ m+1 by omega)).le
      (by norm_num : (0:ℝ)<1/2) (child_succ transfer hp ha i.isLt.le)
    rw [Kmat_smul, tower_Kmat _ _ _ hg] at h'
    exact h'
  · intro z
    exact sub_nonneg.mp (tail_nonneg (show 0 ≤ b by linarith) hb.le
      (by norm_num : (0:ℝ)<1/2) (syncBound m) F z)
  · exact next_loss transfer hp ha (le_refl m) hb
      (show (0:ℝ)<1/8 by norm_num) le_rfl hsync.1 hsync.2

end
end SmoothLift.Attempt
