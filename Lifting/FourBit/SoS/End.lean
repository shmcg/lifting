module

public import Lifting.FourBit.SoS.Reconstruct
public import Lifting.FourBit.SoS.Tower
public import Lifting.FourBit.SoS.SwitchOps
public import Lifting.FourBit.SoS.Projection
public import Lifting.FourBit.SoS.Recovery

/-!
# The end of the switching chain
The product of reverse G4 kernels equals the fiber profile. Pulling its
low-degree matrix approximation back along the bijection between observation
words and pairs (column word, output word) gives the form used in recovery.
-/

@[expose] public section

noncomputable section
namespace SOSLift.End
open Finset Matrix FinalDegree Unconditional Switch Gadget Projection
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
variable {n d : ℕ} {r J : Type}

def join (n : ℕ) : (Col (Fin n) × Word (Fin n)) ≃ (Fin n → Y) where
  toFun p i := (p.1 i, p.2 i)
  invFun y := (fun i => (y i).1, fun i => (y i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def embed (y : Fin n → Y) : W n := fun i => .inr (y i)

lemma earlier_law (b : ℝ) (z : I) : ∑ y, uniform y * kernel b y z = law b z := by
  have h := tower b 1 (by norm_num) (fun w => if w=z then (1:ℝ) else 0)
  have one (f : I → ℝ) : avg (law 1) f = ∑ y, uniform y * f (.inr y) := by
    rw [avg, Fintype.sum_sum_type]
    simp [law]
  rw [one, div_one] at h
  simp only [← kernel_eval, avg, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true] at h
  exact h

lemma weighted_obs (g : (Fin n → Y) → ℝ) :
    (∑ y, (∏ i, uniform (y i)) * g y) = 𝔼 y, g y := by
  simp only [uniform, prod_const, card_univ, ← Finset.mul_sum, expect_eq_sum_div_card,
    Fintype.card_fun, Y, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, div_eq_inv_mul,
    mul_one, inv_pow]
  norm_num [mul_comm]

lemma sample_one (y : Y) (x : I) :
    (∑ e, if Sum.inl (sample y.1 y.2 e) = x then (1/2:ℝ) else 0) = kernel 0 y x := by
  cases x with
  | inl x =>
    obtain ⟨b,z⟩ := y
    have hit : bit x b = z ↔ sample b z true = x ∨ sample b z false = x := by
      revert x z b
      decide
    have ne : sample b z true ≠ sample b z false :=
      (sample_injective b z).ne (by decide)
    simp only [kernel, Fintype.sum_bool, Sum.inl.injEq, hit, sub_zero]
    by_cases h : sample b z true = x
    · subst x; simp [ne.symm]
    · simp [h]
  | inr x => simp [kernel]

lemma to_profile (A : Addr (Fin n) → Mat r) (c : Col (Fin n)) (z : Word (Fin n)) :
    Kmat 0 1 (input A) (embed (join n (c,z))) = profile A c z := by
  ext u v
  let φ : Fin n → Bool → I := fun i e => Sum.inl (sample (c i) (z i) e)
  have h := independent_draw (fun (_ : Fin n) (_ : Bool) => (1/2 : ℝ)) φ
    (fun w => input A w u v)
  have hs (i : Fin n) (x : I) :
      (∑ e, if φ i e = x then (1/2:ℝ) else 0) = kernel 0 (c i,z i) x :=
    sample_one (c i,z i) x
  simp_rw [hs] at h
  simp only [Kmat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, zero_div, embed, join,
    Equiv.coe_fn_mk, kernelAll, profile, Finset.expect, card_univ, Fintype.card_fun,
    Fintype.card_bool, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_pow, NNRat.cast_ofNat, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [← h]
  simp only [prod_const, card_univ, one_div, inv_pow, ← Finset.mul_sum]
  rfl

variable [Fintype r] [DecidableEq r]

omit [Fintype r] in
lemma target_bound (b : ℝ) (hb : 0 < b)
    (A : Addr (Fin n) → Mat r) (hA : ∀ x, A x ≤ 1) :
    Kmat 0 b (input A) ≤ (1 : W n → Mat r) := by
  have h := Kmat_mono le_rfl hb.le hb (G := input A) (H := fun _ => 1)
    (fun _ => hA _)
  rw [Kmat_constant] at h
  exact h

def Witness (A : Addr (Fin n) → Mat r) (d : ℕ) (err : ℝ) : Prop :=
    ∃ (k : ℕ) (H : Col (Fin n) → Word (Fin n) → Matrix (Fin k) r ℝ),
      (∀ c j i, DegreeLT d (fun z => H c z j i)) ∧
      (𝔼 p : Col (Fin n) × Word (Fin n),
        ‖profile A p.1 p.2 - (H p.1 p.2)ᴴ * H p.1 p.2‖) ≤ err
lemma pullback [Fintype J] {A : Addr (Fin n) → Mat r} {err : ℝ}
    {b : ℝ} (hb : 0 < b)
    (H : (Fin n → Y) → Matrix J r ℝ)
    (hH : ∀ j i, DegreeLT d (fun y => H y j i))
    (h : ∑ y : Fin n → Y, (∏ i, uniform (y i)) *
      ‖(∑ x : W n, (∏ i, kernel b (y i) (x i)) • Kmat 0 b (input A) x) -
         (H y)ᴴ * H y‖ ≤ err) : Witness A d err := by
  let eqv := (Fintype.equivFin J).symm
  let G := fun (c : Col (Fin n)) (z : Word (Fin n)) =>
    (H (join n (c,z))).submatrix eqv id
  refine ⟨Fintype.card J, G, ?_, ?_⟩
  · intro c j i
    exact (hH (eqv j) i).comp (fun a z => (c a, z))
  let E := fun y : Fin n → Y =>
    ‖(∑ x : W n, (∏ i, kernel b (y i) (x i)) • Kmat 0 b (input A) x) -
       (H y)ᴴ * H y‖
  apply le_trans _ h
  rw [weighted_obs]
  refine le_of_eq (Fintype.expect_equiv (join n) _ E ?_)
  rintro ⟨c,z⟩
  have hc : (∑ x : W n, (∏ i, kernel b (join n (c,z) i) (x i)) • Kmat 0 b (input A) x)
      = profile A c z := by
    rw [← to_profile, ← tower_Kmat 0 b 1 hb]
    simp only [Kmat, div_one, embed, kernelAll]
  dsimp only [E, G]
  rw [hc, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rfl

/-- Penultimate-frame formulation at an arbitrary cutoff and target error.
A single frame V is required for all outputs of a given A. -/
def LastCut (n : ℕ) (r : Type) [Fintype r] [DecidableEq r] (a b L η δ : ℝ) : Prop :=
  ∀ A : Addr (Fin n) → Mat r, (∀ x, (A x).PosSemidef) → (∀ x, A x ≤ 1) →
    ∃ (J : Type) (_ : Fintype J) (V : W n → Matrix J r ℝ),
      gram V = Kmat 0 a (input A) + η • (1 : W n → Mat r) ∧
      gram (cut a b L V) ≤ Kmat 0 b (input A) + η • (1 : W n → Mat r) ∧
      (Kmat 0 b (input A) + η • (1 : W n → Mat r)) - gram (cut a b L V) ≤
        δ • (Kmat 0 b (input A) + η • (1 : W n → Mat r))

theorem cut_smooth {a b L η δ : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hs : LastCut n r a b L η δ) :
    Smooth (Fin n) r d (η + (1+η)*δ +
      2 * Fintype.card r * (1+η) * Real.exp ((L - rate a b * d)/2)) := by
  classical
  intro A hpos hA
  obtain ⟨J,_,V,hV,hU,hδU⟩ := hs A hpos hA
  have hbound (x : W n) : gram V x ≤ (1+η) • (1 : Mat r) := by
    rw [hV, add_smul, one_smul]
    exact add_le_add (target_bound a ha A hA x) le_rfl
  obtain ⟨G,hG,hproj,htail⟩ := Reconstruct.project (d:=d) (L:=L) ha hab hb V hbound
  have hk (i : Fin n) (y : Y) (x : I) : 0 ≤ kernel b y x := by
    have h := sub_nonneg.mpr hb
    have h0 := ha.trans hab
    cases x <;> simp only [kernel] <;> split <;> positivity
  have law_eq (x : W n) : earlier (fun _ => kernel b) (fun _ => uniform) x =
      Tensor.mass (fun _ => law b) x := by
    simp only [earlier, Tensor.mass, earlier_law]
  have teq (x : ℝ) : Real.exp (x/2)^2 = Real.exp x := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  obtain ⟨H,hd,he⟩ := final_projection (fun _ => kernel b) hk (fun _ => kernel_one b)
    (fun _ => uniform) (fun _ _ => by norm_num [uniform]) (fun _ => uniform_total)
    (Kmat 0 b (input A)) (cut a b L V) G hG hη hδ
    (Real.exp_pos ((L-rate a b*d)/2)).le (target_bound b (ha.trans hab) A hA)
    hU hδU (by simpa only [law_eq] using hproj) (by simpa only [law_eq, teq] using htail)
  exact pullback (ha.trans hab) H hd he

end SOSLift.End
