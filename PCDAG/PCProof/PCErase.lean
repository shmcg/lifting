import PCProof.PCProjection
import PCProof.PCRemoval

/-!
# The erasure graph of uncertified tables

The left vertices are full tables. On the right a mask is paired with a
full word, whose bits off the mask are fresh independent dummy bits. This
keeps the vertex set a product without changing the bad edge mass. The
only hypothesis of the small-cover theorem is entropy contraction.
-/

namespace PCAll.Erase
noncomputable section
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Probability of a cell being revealed. -/
def rate : ℝ := 1/4096

/-- A full word with independent uniform bits. -/
def left (_ : V → Bool) : ℝ := 1 / Fintype.card (V → Bool)

/-- A mask and independent uniform bits, including off-mask bits. -/
def right (z : Finset V × (V → Bool)) : ℝ := weight rate univ z.1 * left z.2

/-- The bad edge measure includes the uniform completion on off-mask cells. -/
def edge (B : Set (V → Bool)) (r : ℕ) (x : V → Bool) (z : Finset V × (V → Bool)) : ℝ :=
  if x ∈ B ∧ ¬Cert B z.1 x r then
    if ∀ i ∈ z.1, x i = z.2 i then
      left x * weight rate univ z.1 / 2^(Fintype.card V - z.1.card)
    else 0
  else 0

theorem left_pos (x : V → Bool) : 0 < left x := by
  unfold left
  positivity

omit [DecidableEq V] in
theorem weight_pos (P : Finset V) : 0 < weight rate univ P := by
  unfold weight
  exact mul_pos (pow_pos (by norm_num [rate]) _) (pow_pos (by norm_num [rate]) _)

theorem right_pos (z : Finset V × (V → Bool)) : 0 < right z :=
  mul_pos (weight_pos z.1) (left_pos z.2)

theorem edge_nonneg (B : Set (V → Bool)) (r : ℕ) (x : V → Bool)
    (z : Finset V × (V → Bool)) : 0 ≤ edge B r x z := by
  have := left_pos x
  have := weight_pos z.1
  unfold edge
  split_ifs <;> positivity

/-- The compatible right words are in bijection with the off-mask bits. -/
private def completions (P : Finset V) (x : V → Bool) :
    {w : V → Bool // ∀ i ∈ P, x i = w i} ≃ (↥(Pᶜ : Finset V) → Bool) where
  toFun w i := w.val i.val
  invFun b := ⟨fun i => if h : i ∈ P then x i else b ⟨i, mem_compl.mpr h⟩,
    fun i hi => by simp [hi]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ P
    · simp [hi,w.property i hi]
    · simp [hi]
  right_inv b := by
    funext i
    simp [mem_compl.mp i.property]

theorem completion_count (P : Finset V) (x : V → Bool) :
    (univ.filter fun w : V → Bool => ∀ i ∈ P, x i = w i).card =
      2^(Fintype.card V - P.card) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (completions P x), Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, card_compl]

theorem edge_mask (B : Set (V → Bool)) (r : ℕ) (x : V → Bool) (P : Finset V) :
    (∑ w : V → Bool, edge B r x (P,w)) =
      weight rate univ P * (if x ∈ B ∧ ¬Cert B P x r then (1 : ℝ) else 0) /
        Fintype.card (V → Bool) := by
  by_cases h : x ∈ B ∧ ¬Cert B P x r
  · simp only [edge, if_pos h, mul_one]
    rw [← sum_filter, sum_const, completion_count, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel₀ _ (by positivity)]
    unfold left
    ring
  · simp [edge,h]

/-- The dummy bits do not change the bad probability in the projection lemma. -/
theorem edge_mass (B : Set (V → Bool)) (r : ℕ) :
    (∑ x, ∑ z, edge B r x z) = badMass rate B r := by
  simp_rw [Fintype.sum_prod_type, edge_mask]
  rw [sum_comm, badMass, powerset_univ]
  simp only [mul_sum, sum_div]

/-- A deletion leaves every compatible projection of a surviving table
certifiable, except on the right exceptional set. -/
structure Cover (B : Set (V → Bool)) (r : ℕ) where
  L : Finset (V → Bool)
  M : Finset (Finset V × (V → Bool))
  mass : (∑ x ∈ L, left x) + (∑ z ∈ M, right z) ≤ 1/10^(r+1)
  survives : ∀ x ∈ B, x ∉ L → ∀ P w, (P,w) ∉ M → (∀ i ∈ P, x i = w i) →
    Cert B P x r

private theorem absorb {r : ℕ} (hr : 16 ≤ r) :
    (8 : ℝ) * (1 / 2000^(r+1)) ≤ (1 / 10^(r+1))^3 := by
  rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  have h : (8:ℝ) ≤ 2^(r+1) := by
    exact le_trans (show (8:ℝ) ≤ 2^3 by norm_num)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ 2^(r+1) * ((10:ℝ)^3)^(r+1) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- Specialize the generic weighted graph theorem at rate 1/4096. The
stronger moment estimate allows base 2000 and absorbs both endpoint charges. -/
theorem small_cover (B : Set (V → Bool)) {r : ℕ} (hr : 16 ≤ r)
    (hc : Removal.Packing.Contracts left right (edge B r)) : Nonempty (Cover B r) := by
  obtain ⟨L,M,hcvr,h⟩ := Removal.removal (fun x => (left_pos x).le)
    (fun z => (right_pos z).le) (edge_nonneg B r) hc
  refine ⟨⟨L, M, ?_, ?_⟩⟩
  · rw [edge_mass] at h
    have hbad := badMass_le (a := 2000) (p := rate) (by norm_num) (by norm_num [rate])
      (by norm_num [rate]) B r
    apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
    exact h.trans ((mul_le_mul_of_nonneg_left hbad (by norm_num)).trans (absorb hr))
  · intro x hx hl P w hm he
    by_contra hn
    have hp : 0 < edge B r x (P,w) := by
      simp only [edge, if_pos (show x ∈ B ∧ ¬Cert B P x r from ⟨hx,hn⟩), if_pos he]
      exact div_pos (mul_pos (left_pos x) (weight_pos P)) (by positivity)
    exact (hcvr _ _ hp).elim hl hm


/-- A surviving edge gives a certificate through the right endpoint as well. -/
theorem Cover.cert {B : Set (V → Bool)} {r : ℕ} (C : Cover B r)
    (x : V → Bool) (P : Finset V) (y : V → Bool) (hx : x ∈ B)
    (he : ∀ i ∈ P, x i = y i) (hl : x ∉ C.L) (hm : (P,y) ∉ C.M) :
    Cert B P y r := by
  obtain ⟨T,hT,hk,hw⟩ := C.survives x hx hl P y hm he
  exact ⟨T,hT,hk,fun w h => hw w (fun i hi => (h i hi).trans (he i (hT hi)).symm)⟩

theorem sum_left (L : Finset (V → Bool)) :
    (∑ x ∈ L, left x) = L.card / (Fintype.card (V → Bool) : ℝ) := by
  simp [left, div_eq_mul_inv]

theorem sum_right (M : Finset (Finset V × (V → Bool))) :
    (∑ z ∈ M, right z) =
      ∑ P : Finset V, weight rate univ P *
        ((univ.filter fun y : V → Bool => (P,y) ∈ M).card /
          (Fintype.card (V → Bool) : ℝ)) := by
  have eq : M = univ.filter (fun z => z ∈ M) := by ext; simp
  conv_lhs => rw [eq, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro P _
  rw [← sum_filter]
  simp [right,left,div_eq_mul_inv]; ring

theorem weight_total (p : ℝ) :
    (∑ P : Finset V, weight p univ P) = 1 := by
  simpa [weight,prod_const,card_compl] using
    (Fintype.prod_add (fun _ : V => p) (fun _ => 1-p)).symm

theorem right_total : (∑ z : Finset V × (V → Bool), right z) = 1 := by
  rw [sum_right]
  simp [weight_total]

end
end PCAll.Erase
