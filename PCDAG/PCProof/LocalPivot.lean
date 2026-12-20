import PCProof.Local
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Choosing one address vector outside all local obstructions

For a fixed partition into masks, a bad selector yields a finite-difference
vector in a vector space whose coordinates record the pinned addresses,
the mask, and the low physical monomial. These vectors are independent.
This replaces the choice of a term order in the leading-monomial argument.
-/

namespace PCL
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K] {k : ℕ}

abbrev Rep (P : Finset (I × Fin k)) (v : I × Fin k → Bool) :=
  {u : I × Fin k → Bool // ∀ a ∈ P, u a = v a}

def pins (P : Finset (I × Fin k)) (x : I → Fin k) : Finset I :=
  Finset.univ.filter fun i => (i, x i) ∈ P

def Works (P : Finset (I × Fin k)) (v : I × Fin k → Bool)
    (H : J → Rep P v → K) (D : ℕ) (x : I → Fin k) : Prop :=
  ∃ b : (Rep P v → K) →ₗ[K] K,
    (∀ j (t : Finset I), t.card < Fintype.card I - D →
      b (fun u => H j u * ∏ i ∈ t, (if u.val (i, x i) then (1 : K) else 0)) = 0) ∧
    (∀ t ⊆ (pins P x)ᶜ, b (fun u => ∏ i ∈ t, (if u.val (i, x i) then (1 : K) else 0)) =
      if t = (pins P x)ᶜ then 1 else 0)

namespace Pivot

open Finset
noncomputable section

/-- The value of a selector on every block meeting P. -/
def key (P : Finset (I × Fin k)) (x : I → Fin k) : ↥P → Fin k :=
  fun p => x p.val.1

omit [Fintype I] [DecidableEq I] in
lemma key_agree (P : Finset (I × Fin k)) {x y : I → Fin k}
    (h : key P x = key P y) (i : I) (a : Fin k) (hp : (i, a) ∈ P) :
    x i = y i :=
  congrFun h ⟨(i,a),hp⟩

lemma pins_agree (P : Finset (I × Fin k)) {x y : I → Fin k}
    (h : key P x = key P y) : pins P x = pins P y := by
  ext i
  simp only [pins, mem_filter, mem_univ, true_and]
  constructor
  · intro hx
    rw [← key_agree P h i _ hx]
    exact hx
  · intro hy
    rw [key_agree P h i _ hy]
    exact hy

/-- Set exactly the selected free positions according to z, leaving all
other unpinned entries false. -/
def test (P : Finset (I × Fin k)) (v : I × Fin k → Bool)
    (x : I → Fin k) (z : I → Bool) : Rep P v :=
  ⟨fun a => if a ∈ P then v a else if x a.1 = a.2 then z a.1 else false,
    fun _ ha => if_pos ha⟩

/-- A forced coordinate contributes no difference. -/
def wt (S : Finset I) (i : I) (b : Bool) : K :=
  if b then 1 else if i ∈ S then 0 else -1

def diff (P : Finset (I × Fin k)) (v : I × Fin k → Bool)
    (x : I → Fin k) : (Rep P v → K) →ₗ[K] K where
  toFun f := ∑ z : I → Bool, (∏ i, (wt (pins P x) i (z i) : K)) * f (test P v x z)
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' a f := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ac_rfl

def mon (P : Finset (I × Fin k)) (v : I × Fin k → Bool)
    (y : I → Fin k) (t : Finset I) (u : Rep P v) : K :=
  ∏ i ∈ t, (if u.val (i, y i) then (1 : K) else 0)

def factor (P : Finset (I × Fin k)) (x y : I → Fin k)
    (t : Finset I) (i : I) (a : Bool) : K :=
  (wt (pins P x) i a : K) *
    (if i ∈ t then if x i = y i then if a then 1 else 0 else 0 else 1)

lemma diff_prod (P : Finset (I × Fin k)) (v : I × Fin k → Bool)
    (x y : I → Fin k) (t : Finset I) (ht : t ⊆ (pins P y)ᶜ) :
    diff P v x (mon P v y t) = ∏ i, ∑ a, (factor P x y t i a : K) := by
  rw [Fintype.prod_sum]
  change (∑ z : I → Bool, (∏ i, (wt (pins P x) i (z i) : K)) *
    (mon P v y t (test P v x z) : K)) = _
  apply Finset.sum_congr rfl
  intro z _
  unfold mon
  rw [← Fintype.prod_ite_mem t, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ t
  · have hn := Finset.mem_compl.mp (ht hi)
    simp only [pins, mem_filter, mem_univ, true_and] at hn
    by_cases ha : x i = y i <;> simp [factor, hi, test, hn, ha]
  · simp [factor, hi]

lemma diff_diag (P : Finset (I × Fin k)) (v : I × Fin k → Bool)
    (x : I → Fin k) (t : Finset I) (ht : t ⊆ (pins P x)ᶜ) :
    (diff P v x (mon P v x t) : K) = if t = (pins P x)ᶜ then 1 else 0 := by
  rw [diff_prod P v x x t ht]
  by_cases h : t = (pins P x)ᶜ
  · rw [if_pos h, h]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ pins P x <;> simp [factor, wt, hi]
  · rw [if_neg h]
    obtain ⟨i,hi,hit⟩ := Finset.not_subset.mp (fun hc => h (Finset.Subset.antisymm ht hc))
    have hn := Finset.mem_compl.mp hi
    apply Finset.prod_eq_zero (mem_univ i)
    simp [factor, wt, hit, hn]

lemma diff_off (P : Finset (I × Fin k)) (v : I × Fin k → Bool)
    (x y : I → Fin k) (h : key P x = key P y) (hne : x ≠ y)
    (t : Finset I) (ht : t ⊆ (pins P y)ᶜ) :
    (diff P v x (mon P v y t) : K) = 0 := by
  rw [diff_prod P v x y t ht]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hn : i ∉ pins P x := by
    intro hp
    exact hi (key_agree P h i (x i) (Finset.mem_filter.mp hp).2)
  apply Finset.prod_eq_zero (mem_univ i)
  by_cases hit : i ∈ t <;> simp [factor, wt, hit, hn, hi]

/-- Encode the addresses in t by at most d choices among k. -/
def pos {d : ℕ} (t : Finset I) (ht : t.card ≤ d) : ↥t ↪ Fin d :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using ht))

def read {d : ℕ} (hk : 0 < k) (t : Finset I) (a : Fin d → Fin k) : I → Fin k :=
  fun i => if hi : i ∈ t then
    if ht : t.card ≤ d then a (pos t ht ⟨i,hi⟩) else ⟨0,hk⟩
    else ⟨0,hk⟩

omit [Fintype I] in
lemma read_exists {d : ℕ} (hk : 0 < k) (t : Finset I) (ht : t.card ≤ d)
    (x : I → Fin k) : ∃ a : Fin d → Fin k, ∀ i ∈ t, read hk t a i = x i := by
  let g : ↥t → Fin k := fun i => x i.val
  let z : Fin d → Fin k := fun _ => ⟨0,hk⟩
  refine ⟨Function.extend (pos t ht) g z, ?_⟩
  intro i hi
  unfold read
  rw [dif_pos hi, dif_pos ht, (pos t ht).injective.extend_apply]

abbrev TestIndex (I J : Type) [Fintype I] (k D : ℕ) :=
  J × Finset I × (Fin (Fintype.card I - D) → Fin k)

def sample {P : Finset (I × Fin k)} {v : I × Fin k → Bool}
    (H : J → Rep P v → K) (D : ℕ) (hk : 0 < k) (a : TestIndex I J k D) :
    Rep P v → K :=
  fun u => H a.1 u * mon P v (read hk a.2.1 a.2.2) a.2.1 u

def vec (P : Finset (I × Fin k)) (v : I × Fin k → Bool)
    (H : J → Rep P v → K) (D : ℕ) (hk : 0 < k) (x : I → Fin k) :
    (TestIndex I J k D × (↥P → Fin k)) → K :=
  fun a => if key P x = a.2 then diff P v x (sample H D hk a.1) else 0

omit [Fintype J] in
/-- A dependence among restricted differences on the bad selectors
would give a witness for one of them. Only equal-key terms are needed. -/
lemma indep (P : Finset (I × Fin k)) (v : I × Fin k → Bool)
    (H : J → Rep P v → K) (D : ℕ) (hk : 0 < k) :
    LinearIndependent K (fun x : {x : I → Fin k // ¬ Works P v H D x} =>
      vec P v H D hk x.val) := by
  classical
  let E := {x : I → Fin k // ¬ Works P v H D x}
  let L : E → (Rep P v → K) →ₗ[K] K := fun x => diff P v x.val
  rw [Fintype.linearIndependent_iff]
  intro f hf x
  by_contra hx
  let b : (Rep P v → K) →ₗ[K] K :=
    ∑ y : E, if key P y.val = key P x.val then f y • L y else 0
  have van (a : TestIndex I J k D) : b (sample H D hk a) = 0 := by
    have h := congrFun hf (a, key P x.val)
    simp only [sum_apply, Pi.smul_apply, vec, Pi.zero_apply] at h
    unfold b
    rw [LinearMap.sum_apply]
    apply Eq.trans _ h
    apply Finset.sum_congr rfl
    intro y _
    by_cases hkey : key P y.val = key P x.val <;> simp [hkey, L]
  apply x.property
  refine ⟨(f x)⁻¹ • b, ?_, ?_⟩
  · intro j t ht
    obtain ⟨a,ha⟩ := read_exists hk t (le_of_lt ht) x.val
    have heq : (fun u : Rep P v =>
        H j u * ∏ i ∈ t, (if u.val (i,x.val i) then (1 : K) else 0)) =
        sample H D hk (j,t,a) := by
      funext u
      unfold sample mon
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      change (if u.val (i,x.val i) then (1 : K) else 0) =
        (if u.val (i,read hk t a i) then (1 : K) else 0)
      rw [ha i hi]
    rw [heq, LinearMap.smul_apply, van, smul_zero]
  · intro t ht
    change ((f x)⁻¹ • b) (mon P v x.val t) = _
    unfold b
    rw [LinearMap.smul_apply, LinearMap.sum_apply, Fintype.sum_eq_single x]
    · rw [if_pos rfl, LinearMap.smul_apply]
      unfold L
      rw [diff_diag P v x.val t ht, inv_smul_smul₀ hx]
    · intro y hne
      by_cases hkey : key P y.val = key P x.val
      · rw [if_pos hkey, LinearMap.smul_apply]
        unfold L
        rw [diff_off P v y.val x.val hkey (fun he => hne (Subtype.ext he)) t ht,
          smul_zero]
      · rw [if_neg hkey, LinearMap.zero_apply]

end
end Pivot

theorem pivot_bound (P : Finset (I × Fin k)) (v : I × Fin k → Bool)
    (H : J → Rep P v → K) (D : ℕ) (hk : 0 < k) :
    {x : I → Fin k | ¬ Works P v H D x}.ncard ≤
      Fintype.card J * 2^Fintype.card I * k^(Fintype.card I - D) * 2^Fintype.card I * k^P.card := by
  classical
  have h := (Pivot.indep P v H D hk).fintype_card_le_finrank
  rw [Module.finrank_pi] at h
  simp only [Pivot.TestIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_coe, ← mul_assoc] at h
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  apply le_trans h
  apply Nat.mul_le_mul_right
  exact Nat.le_mul_of_pos_right _ (by positivity)

end PCL
