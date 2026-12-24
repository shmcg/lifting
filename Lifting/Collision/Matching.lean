module

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.NormNum
/-!
# Uniform matching pseudoexpectations on Boolean maps

For any number of source pigeons, define a single real linear functional on
logical inputs. It is normalized (`matching_one`), bounded by one in absolute
value on all subcube indicators (`matching_abs`), and agrees on sufficiently
narrow subcubes with the distribution obtained by assigning the touched pigeons
distinct words. This gives `matching_nonneg` and `matching_zero` directly.

The simultaneous choice of all Walsh moments matters. We later apply the same
functional to many different rectangle profiles, possibly arising from
different protocols.
-/
public section

noncomputable section
namespace Collision

open Finset
open scoped BigOperators
variable {n l : ℕ}

/-- Number of specified bits of a partial map. -/
@[expose] def mwidth (τ : Fin n → Fin l → Option Bool) : ℕ :=
  (univ.filter fun i : Fin n × Fin l => (τ i.1 i.2).isSome).card

/-- The indicator of the complete maps agreeing with a partial map. -/
@[expose] def mcube (τ : Fin n → Fin l → Option Bool) (z : Fin n → Fin l → Bool) : ℝ :=
  if ∀ i j, τ i j = none ∨ τ i j = some (z i j) then 1 else 0


open Cslib.BitString

/-- The ordinary expectation from a partial matching. We start with any global map
injective on the relevant pigeons and then uniformly permute the holes. -/
private def sym (z : Fin n → Fin l → Bool) :
    ((Fin n → Fin l → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 π : Equiv.Perm (Fin l → Bool), f (fun i => π (z i))
  map_add' f g := by simp only [Pi.add_apply, expect_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_expect]

private def walsh (S : Finset (Fin n × Fin l)) (z : Fin n → Fin l → Bool) : ℝ :=
  chi ℝ S (Function.uncurry z)

private def touched (S : Finset (Fin n × Fin l)) : Finset (Fin n) :=
  S.image Prod.fst

private def injects (S : Finset (Fin n × Fin l)) (z : Fin n → Fin l → Bool) : Prop :=
  ∀ i ∈ touched S, ∀ j ∈ touched S, z i = z j → i = j

private theorem injects_mono {S T : Finset (Fin n × Fin l)} {z : Fin n → Fin l → Bool}
    (h : S ⊆ T) (hz : injects T z) : injects S z := by
  have hsub : touched S ⊆ touched T := image_subset_image h
  exact fun i hi j hj => hz i (hsub hi) j (hsub hj)

/-- Uniform injections give consistent marginals. In fact any two lists of distinct
holes on the same pigeon set are related by a permutation of all holes. -/
private theorem sym_eq (S : Finset (Fin n × Fin l)) (x y : Fin n → Fin l → Bool)
    (hx : injects S x) (hy : injects S y) : sym x (walsh S) = sym y (walsh S) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : touched S => y i) (fun i : touched S => x i)
    (fun i j h => Subtype.ext (hy i i.property j j.property h))
    (fun i j h => Subtype.ext (hx i i.property j j.property h))
  let e : Equiv.Perm (Equiv.Perm (Fin l → Bool)) :=
    { toFun := fun π => σ.trans π
      invFun := fun π => σ.symm.trans π
      left_inv := by intro π; ext; simp
      right_inv := by intro π; ext; simp }
  change (𝔼 π : Equiv.Perm (Fin l → Bool), walsh S (fun i => π (x i))) =
    𝔼 π : Equiv.Perm (Fin l → Bool), walsh S (fun i => π (y i))
  refine Fintype.expect_equiv e _ _ fun π => ?_
  unfold walsh chi
  refine prod_congr rfl fun ij hij => ?_
  have h : σ (y ij.1) = x ij.1 := hσ ⟨ij.1, mem_image_of_mem Prod.fst hij⟩
  simp only [Function.uncurry, e, Equiv.coe_fn_mk, Equiv.trans_apply, h]

open scoped Classical in
private def moment (S : Finset (Fin n × Fin l)) : ℝ :=
  if h : ∃ z, injects S z then sym h.choose (walsh S) else 0

private theorem moment_eq {S : Finset (Fin n × Fin l)} {x : Fin n → Fin l → Bool}
    (hx : injects S x) : moment S = sym x (walsh S) := by
  classical
  have h : ∃ z, injects S z := ⟨x, hx⟩
  rw [moment, dite_eq_left h]
  exact sym_eq S _ _ h.choose_spec hx

private theorem moment_abs (S : Finset (Fin n × Fin l)) : |moment S| ≤ 1 := by
  classical
  unfold moment
  split
  · rename_i h
    change |𝔼 π : Equiv.Perm (Fin l → Bool), walsh S (fun i => π (h.choose i))| ≤ 1
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => (abs_chi _ _).le)
  · simp

/-- Matching pseudoexpectation, specified on the Fourier basis. The unused
moments (characters visiting more pigeons than holes) are set to zero. -/
def matching (n l : ℕ) : ((Fin n → Fin l → Bool) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ S : Finset (Fin n × Fin l),
    fourierCoeff (fun x => f (Function.curry x)) S * moment S
  map_add' f g := by simp only [Pi.add_apply, fourierCoeff_add, add_mul, sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, fourierCoeff_const_mul,
      mul_sum, mul_assoc]

private theorem matching_walsh (S : Finset (Fin n × Fin l)) :
    matching n l (walsh S) = moment S := by
  change ∑ T, fourierCoeff (chi ℝ S) T * moment T = _
  simp [fourierCoeff_chi]

/-- Total mass one. -/
theorem matching_one (n l : ℕ) : matching n l (fun _ => 1) = 1 := by
  let z : Fin n → Fin l → Bool := fun _ _ => false
  have hz : injects ∅ z := by simp [injects, touched]
  have h : (fun _ : Fin n → Fin l → Bool => (1 : ℝ)) = walsh ∅ := by
    funext x
    simp [walsh, chi]
  rw [h, matching_walsh, moment_eq hz, ← h]
  exact Fintype.expect_const _

private def bitSupport (τ : Fin n → Fin l → Option Bool) : Finset (Fin n × Fin l) :=
  univ.filter fun i => (τ i.1 i.2).isSome

private def specified (τ : Fin n → Fin l → Option Bool) (ij : Fin n × Fin l) : Bool :=
  (τ ij.1 ij.2).getD false

private theorem agree_iff (τ : Fin n → Fin l → Option Bool) (z : Fin n → Fin l → Bool) :
    (∀ ij ∈ bitSupport τ, specified τ ij = Function.uncurry z ij) ↔
      ∀ i j, τ i j = none ∨ τ i j = some (z i j) := by
  constructor
  · intro h i j
    cases hτ : τ i j with
    | none => exact Or.inl rfl
    | some b =>
      have he := h (i,j) (by simp [bitSupport, hτ])
      exact Or.inr (congrArg some (by simpa [specified, hτ] using he))
  · intro h ij hij
    rcases h ij.1 ij.2 with hn | hs
    · simp [bitSupport, hn] at hij
    · simp [specified, hs, Function.uncurry]

/-- Walsh expansion of a subcube. Its coefficient absolute sum is one. -/
private theorem scaled_cube (τ : Fin n → Fin l → Option Bool) :
    ((2:ℝ) ^ mwidth τ) • mcube τ =
    ∑ S ∈ (bitSupport τ).powerset, chi ℝ S (specified τ) • walsh S := by
  funext z
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, walsh]
  rw [sum_powerset_chi_mul_chi]
  simp only [agree_iff, mcube]
  split <;> simp [bitSupport, mwidth]

private theorem scaled_apply (L : ((Fin n → Fin l → Bool) → ℝ) →ₗ[ℝ] ℝ)
    (τ : Fin n → Fin l → Option Bool) :
    ((2:ℝ) ^ mwidth τ) * L (mcube τ) =
    ∑ S ∈ (bitSupport τ).powerset, chi ℝ S (specified τ) * L (walsh S) := by
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L (scaled_cube τ)

/-- No width assumption is needed for the absolute bound. -/
theorem matching_abs (τ : Fin n → Fin l → Option Bool) :
    |matching n l (mcube τ)| ≤ 1 := by
  have hp : 0 < (2:ℝ) ^ mwidth τ := pow_pos (by norm_num) _
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one, ← abs_of_pos hp, ← abs_mul, scaled_apply, abs_of_pos hp]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ (bitSupport τ).powerset, (1 : ℝ) := by
      refine sum_le_sum fun S _ => ?_
      rw [abs_mul, abs_chi, one_mul, matching_walsh]
      exact moment_abs _
    _ = _ := by simp [card_powerset, bitSupport, mwidth]

private theorem exists_injection (τ : Fin n → Fin l → Option Bool) (hw : mwidth τ ≤ 2^l) :
    ∃ z, injects (bitSupport τ) z := by
  let K := touched (bitSupport τ)
  have hK : K.card ≤ 2^l := (card_image_le (s := bitSupport τ) (f := Prod.fst)).trans hw
  have hc : Fintype.card K ≤ Fintype.card (Fin l → Bool) := by
    simpa [Fintype.card_fun] using hK
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i => if h : i ∈ K then e ⟨i,h⟩ else fun _ => false, ?_⟩
  intro i hi j hj h
  change i ∈ K at hi
  change j ∈ K at hj
  simp only [dite_eq_left hi, dite_eq_left hj] at h
  exact congrArg Subtype.val (e.injective h)

private theorem matching_cube (τ : Fin n → Fin l → Option Bool)
    {z : Fin n → Fin l → Bool} (hz : injects (bitSupport τ) z) :
    matching n l (mcube τ) = sym z (mcube τ) := by
  apply mul_left_cancel₀ (pow_ne_zero (mwidth τ) (by norm_num : (2:ℝ) ≠ 0))
  rw [scaled_apply, scaled_apply]
  refine sum_congr rfl fun S hS => ?_
  rw [matching_walsh, moment_eq (injects_mono (mem_powerset.mp hS) hz)]

/-- Narrow subcubes have honest, nonnegative mass. -/
theorem matching_nonneg (τ : Fin n → Fin l → Option Bool) (hw : mwidth τ ≤ 2^l) :
    0 ≤ matching n l (mcube τ) := by
  obtain ⟨z,hz⟩ := exists_injection τ hw
  rw [matching_cube τ hz]
  change 0 ≤ 𝔼 π : Equiv.Perm (Fin l → Bool), mcube τ (fun i => π (z i))
  exact expect_nonneg fun π _ => by unfold mcube; split <;> simp

private theorem touched_of_forces (hl : 0 < l) (τ : Fin n → Fin l → Option Bool)
    {i j : Fin n} (hne : i ≠ j) (h : ∀ z, mcube τ z ≠ 0 → z i = z j) :
    i ∈ touched (bitSupport τ) := by
  by_contra hn
  let z : Fin n → Fin l → Bool := fun a b => specified τ (a,b)
  let w := Function.update z i (fun b => !(z j b))
  have hw : mcube τ w ≠ 0 := by
    have hagree : ∀ ij ∈ bitSupport τ, specified τ ij = Function.uncurry w ij := by
      intro ij hij
      have hne' : ij.1 ≠ i := by
        intro he
        exact hn (he ▸ (mem_image_of_mem Prod.fst hij : ij.1 ∈ touched (bitSupport τ)))
      simp [w, z, hne', Function.uncurry]
    rw [mcube, ite_eq_left ((agree_iff τ w).mp hagree)]
    exact one_ne_zero
  have he := congrFun (h w hw) ⟨0,hl⟩
  simp [w, hne.symm] at he

/-- A narrow subcube forcing a fixed collision has no matching mass. -/
theorem matching_zero (hl : 0 < l) (τ : Fin n → Fin l → Option Bool) (hw : mwidth τ ≤ 2^l)
    {i j : Fin n} (hne : i ≠ j) (h : ∀ z, mcube τ z ≠ 0 → z i = z j) :
    matching n l (mcube τ) = 0 := by
  obtain ⟨z,hz⟩ := exists_injection τ hw
  rw [matching_cube τ hz]
  have hi := touched_of_forces hl τ hne h
  have hj := touched_of_forces hl τ hne.symm fun x hx => (h x hx).symm
  change (𝔼 π : Equiv.Perm (Fin l → Bool), mcube τ (fun i => π (z i))) = 0
  refine expect_eq_zero fun π _ => ?_
  by_contra hno
  exact hne (hz i hi j hj (π.injective (h _ hno)))

end Collision
