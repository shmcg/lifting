module

public import Lifting.FourBit.SoS.Unconditional

/-! ## Tensorized flags-to-degree bound for the four-bit channel

A row is either the global mean of the no-flag output, its centered
value on a symbol at time b, or a first flag. Every first flag is charged
one unit of degree. The theorem bounds the total squared energy on any
family with at most L flags and at least d nonconstant-or-flagged rows.
-/

@[expose] public section

noncomputable section
namespace SOSLift.FinalDegree
open Finset Real Local Gadget Unconditional Tensor

abbrev X := Fin 4
abbrev Y := Fin 4 × Bool
abbrev I := X ⊕ Y
abbrev Row := Option (I ⊕ (Y × I))

def law (a : ℝ) : I → ℝ
  | .inl _ => (1-a)/4
  | .inr y => a * uniform y

def fx (f : I → ℝ) (x : X) := f (.inl x)
def fy (f : I → ℝ) (y : Y) := f (.inr y)

def kernel (p : ℝ) (y : Y) : I → ℝ
  | .inl x => if bit x y.1 = y.2 then (1-p)/2 else 0
  | .inr y' => if y=y' then p else 0

def K (p : ℝ) (f : I → ℝ) : I → ℝ
  | .inl x => fx f x
  | .inr y => mean p (channel (fx f) y) (fy f y)

lemma kernel_eval (p : ℝ) (y : Y) (f : I → ℝ) :
    ∑ z, kernel p y z * f z = K p f (.inr y) := by
  rw [Fintype.sum_sum_type]
  simp only [kernel, K, mean, channel, fx, fy, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [add_comm, show (1-p) * ((∑ x, if bit x y.1 = y.2 then f (.inl x) else 0)/2) = ((1-p)/2) * (∑ x, if bit x y.1 = y.2 then f (.inl x) else 0) by ring, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by split <;> ring

lemma kernel_square (p : ℝ) (y : Y) (f : I → ℝ) :
    ∑ z, kernel p y z * (f z)^2 =
      second p (channel (fx f) y) (fiberVar (fx f) y) (fy f y) := by
  rw [kernel_eval p y (fun z => (f z)^2)]
  unfold second fiberVar
  rw [K, show fx (fun z => f z ^ 2) = (fun x => fx f x ^2) from rfl]
  simp only [mean, fx, fy]
  ring

lemma kernel_one (p : ℝ) (y : Y) : ∑ z, kernel p y z = 1 := by
  have h := kernel_eval p y (fun _ => 1)
  simp only [mul_one, K, show fx (fun _ => 1) = (fun _ => 1) from rfl, fy, channel_const, mean] at h
  linarith

lemma kernel_var (p : ℝ) (y : Y) (f : I → ℝ) :
    ∑ z, kernel p y z * (f z - K p f (.inr y))^2 =
      varMix p (channel (fx f) y) (fiberVar (fx f) y) (fy f y) := by
  have h := avg_sq (kernel p y) (kernel_one p y) f
  rw [kernel_square, second_split] at h
  unfold var avg at h
  rw [kernel_eval p y f] at h
  simp only [K] at h ⊢
  linarith

lemma law_avg (a : ℝ) (f : I → ℝ) : avg (law a) f =
    switchedMean uniform a (channel (fx f)) (fy f) := by
  unfold switchedMean mean
  rw [fiber_avg]
  unfold avg
  rw [Fintype.sum_sum_type]
  simp only [law, fx, fy, mul_assoc, ← Finset.mul_sum]
  ring

lemma law_one (a : ℝ) : ∑ z, law a z = 1 := by
  have h := law_avg a (fun _ => 1)
  simp only [avg, show fx (fun _ => 1) = (fun _ => 1) from rfl, fy, mul_one, switchedMean, channel_const, mean, uniform_total] at h
  linarith

lemma law_square (a : ℝ) (f : I → ℝ) :
    ∑ z, law a z * (f z)^2 =
      inputEnergy uniform a (channel (fx f)) (fiberVar (fx f)) (fy f) := by
  have h := law_avg a (fun z => (f z)^2)
  unfold inputEnergy second fiberVar
  rw [show (∑ z, law a z * (f z)^2) = _ from h]
  unfold switchedMean mean avg
  rw [show fx (fun z => f z ^ 2) = (fun x => fx f x ^2) from rfl]
  simp only [fx, fy, sub_add_cancel, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma tower (a b : ℝ) (hb : 0 < b) (f : I → ℝ) :
    avg (law b) (K (a/b) f) = avg (law a) f := by
  rw [law_avg, law_avg]
  have hy : avg uniform (fy (K (a/b) f)) =
      mean (a/b) (avg uniform (channel (fx f))) (avg uniform (fy f)) := by
    unfold avg mean
    simp only [fy,K,mean,Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold switchedMean
  rw [hy, show fx (K (a/b) f) = fx f from rfl]
  unfold mean
  field_simp
  ring

lemma law_variance (a b : ℝ) (hb : 0 < b) (f : I → ℝ) :
    var (law b) (K (a/b) f) = (∑ z, law a z * (f z)^2) - (avg (law a) f)^2 -
      flagEnergy uniform a b (channel (fx f)) (fiberVar (fx f)) (fy f) := by
  have h := avg_sq (law b) (law_one b) (K (a/b) f)
  rw [tower a b hb, law_square] at h
  rw [law_square]
  have hf : inputEnergy uniform b (channel (fx (K (a/b) f)))
      (fiberVar (fx (K (a/b) f))) (fy (K (a/b) f)) +
      flagEnergy uniform a b (channel (fx f)) (fiberVar (fx f)) (fy f) =
      inputEnergy uniform a (channel (fx f)) (fiberVar (fx f)) (fy f) := by
    unfold inputEnergy flagEnergy
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    have g := conserve (a/b) b (channel (fx f) y) (fiberVar (fx f) y) (fy f y)
    rw [mul_div_cancel₀ _ hb.ne', ← second_split] at g
    rw [show fx (K (a/b) f) = fx f from rfl,
      show fy (K (a/b) f) y = mean (a/b) (channel (fx f) y) (fy f y) from rfl, g]
    ring
  linarith only [h, hf]

def wt (a b : ℝ) : Row → ℝ
  | none => 1
  | some (.inl z) => law b z
  | some (.inr (y,z)) => b * uniform y * kernel (a/b) y z

def first : Row → ℝ
  | some (.inr _) => 1
  | _ => 0

def degree : Row → ℝ
  | none => 0
  | _ => 1

def eval (a b : ℝ) (f : I → ℝ) : Row → ℝ
  | none => avg (law a) f
  | some (.inl z) => K (a/b) f z - avg (law a) f
  | some (.inr (y,z)) => f z - K (a/b) f (.inr y)

def kernelAll (p : ℝ) : I → I → ℝ
  | .inl x => fun z => if z = .inl x then 1 else 0
  | .inr y => kernel p y

lemma kernelAll_eval (p : ℝ) (z : I) (f : I → ℝ) :
    ∑ i, kernelAll p z i * f i = K p f z := by
  cases z with
  | inl x => simp [kernelAll, K, fx]
  | inr y => exact kernel_eval p y f

def mat (a b : ℝ) : Row → I → ℝ
  | none => law a
  | some (.inl z) => fun i => kernelAll (a/b) z i - law a i
  | some (.inr (y,z)) => fun i => (if i = z then 1 else 0) - kernel (a/b) y i

lemma mat_eval (a b : ℝ) (r : Row) (f : I → ℝ) :
    ∑ i, mat a b r i * f i = eval a b f r := by
  rcases r with _|z|⟨y,z⟩
  · rfl
  · simp only [mat, sub_mul, sum_sub_distrib, kernelAll_eval, eval, avg]
  · simp only [mat, sub_mul, sum_sub_distrib, kernel_eval, eval]; simp

def rate (a b : ℝ) := degreeTilt a b (Real.sqrt (1/2))

lemma local_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (f : I → ℝ) :
    ∑ r, wt a b r * exp (-1*first r + rate a b*degree r) *
      (∑ i, mat a b r i * f i)^2 ≤ ∑ i, law a i * (f i)^2 := by
  have h0 : 0 < b := ha.trans hab
  have hV : (∑ z, law b z * exp (rate a b) * (K (a/b) f z - avg (law a) f)^2) =
      exp (rate a b) * var (law b) (K (a/b) f) := by
    unfold var
    rw [tower a b h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hD : (∑ y, ∑ z, b * uniform y * kernel (a/b) y z *
      exp (-1+rate a b) * (f z - K (a/b) f (.inr y))^2) =
      exp (-1+rate a b) * flagEnergy uniform a b (channel (fx f)) (fiberVar (fx f)) (fy f) := by
    unfold flagEnergy
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← kernel_var, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mat_eval]
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [wt, first, degree, eval, mul_zero, mul_one, zero_add, exp_zero,
    one_mul]
  rw [hV,hD,law_variance a b h0, law_avg, law_square, ← add_assoc]
  exact four_address_degree (fx f) (fy f) ha hab hb

lemma law_nn {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (z : I) : 0 ≤ law a z := by
  have := sub_nonneg.mpr ha'
  cases z <;> simp only [law, uniform] <;> positivity

lemma wt_nn {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (r : Row) : 0 ≤ wt a b r := by
  have h0 := ha.trans hab
  have : 0 ≤ 1-a/b := sub_nonneg.mpr ((div_le_one h0).mpr hab.le)
  rcases r with _|z|⟨y,z⟩
  · exact zero_le_one
  · exact law_nn h0.le hb _
  · cases z <;> simp only [wt, uniform, kernel] <;> split <;> positivity

lemma rate_pos {a b : ℝ} (hab : a < b) : 0 < rate a b := by
  have h : 0 < 1 - Real.sqrt (1/2) := by
    rw [sub_pos, Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
    norm_num
  have : 0 < 1 - exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  apply Real.log_pos
  exact lt_add_of_pos_right _ (mul_pos (mul_pos this h) (sub_pos.mpr hab))

/-- Two-counter form of equation (2) for G4 at arbitrary arity. -/
theorem degree_tail {n : ℕ} {a b L d : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (T : Finset (Fin n → Row))
    (hT : ∀ z ∈ T, (∑ i, first (z i)) ≤ L ∧ d ≤ ∑ i, degree (z i))
    (f : (Fin n → I) → ℝ) :
    (∑ z ∈ T, mass (fun _ => wt a b) z *
        (applyWord (fun _ => mat a b) f z)^2) ≤
      exp (L - rate a b * d) * ∑ x, mass (fun _ => law a) x * (f x)^2 := by
  simpa only [one_mul] using
    two_counter (n:=n) (fun _ => law a) (fun _ => wt a b) (fun _ => first)
      (fun _ => degree) (fun _ => mat a b) (s:=1) (t:=rate a b) (L:=L) (L':=d)
      (fun _ => law_nn ha.le (hab.le.trans hb)) (fun _ => wt_nn ha hab hb)
      zero_le_one (rate_pos hab).le (fun _ => local_bound ha hab hb) T hT f

end SOSLift.FinalDegree
