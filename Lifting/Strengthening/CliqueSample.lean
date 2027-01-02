import Lifting.Strengthening.CliqueModel
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand

/-! Upper bound using pairwise independent samples. Pad to a field of size
p in (n, 2n] with zero signs, and take the family of all affine maps on the
field, including the constant maps. This uses p² samples and avoids any
convex-hull sparsification. -/
noncomputable section
namespace CliqueLP
open Finset Balanced
open scoped BigOperators Classical

variable {n d : ℕ} {a : ℝ}
variable {K : Type} [Field K] [Fintype K]

def sample (r : K × K) (i : K) := r.1 * i + r.2

lemma pair_equiv (i j : K) (hij : i ≠ j) :
    Function.Bijective (fun r : K × K => (sample r i, sample r j)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  rintro ⟨s,t⟩ ⟨u,v⟩ he
  simp only [sample,Prod.mk.injEq] at he
  have hs : s = u := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hij)
    linear_combination he.1 - he.2
  subst u
  simp [add_left_cancel he.1]

lemma sample_pair (h : K → ℝ) (i j : K) (hij : i ≠ j) :
    (∑ r : K × K, h (sample r i) * h (sample r j)) = (∑ t, h t)^2 := by
  let e := Equiv.ofBijective _ (pair_equiv i j hij)
  calc
    _ = ∑ t : K × K, h t.1 * h t.2 :=
      Equiv.sum_comp e (fun t : K × K => h t.1 * h t.2)
    _ = _ := by rw [Fintype.sum_prod_type,sq,sum_mul]; simp_rw [mul_sum]

lemma sample_sq (h : K → ℝ) (i : K) :
    (∑ r : K × K, h (sample r i) * h (sample r i)) =
    (Fintype.card K : ℝ) * ∑ t, h t * h t := by
  have he (s : K) : (∑ t, h (s*i+t) * h (s*i+t)) = ∑ t, h t * h t :=
    Equiv.sum_comp (Equiv.addLeft (s*i)) (fun t => h t * h t)
  rw [Fintype.sum_prod_type]
  simp only [sample,he,sum_const,card_univ,nsmul_eq_mul]

lemma sample_moment (h : K → ℝ) (e : Fin d ↪ K) :
    (∑ r : K × K, (∑ i, h (sample r (e i)))^2) =
      (d:ℝ) * (Fintype.card K : ℝ) * (∑ t, h t * h t) +
      (d:ℝ) * (d-1) * (∑ t, h t)^2 := by
  let S := (∑ t, h t)^2
  let D := (Fintype.card K : ℝ) * ∑ t, h t * h t
  have he (i j : Fin d) :
      (∑ r : K × K, h (sample r (e i)) * h (sample r (e j))) =
      (if j = i then D - S else 0) + S := by
    by_cases hji : j = i
    · subst j; rw [sample_sq,ite_eq_left rfl,sub_add_cancel]
    · rw [sample_pair h _ _ (e.injective.ne (Ne.symm hji)),ite_eq_right hji,zero_add]
  calc
    _ = ∑ i, ∑ j, ∑ r : K × K, h (sample r (e i)) * h (sample r (e j)) := by
      simp only [sq,sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => sum_comm)
    _ = _ := by
      simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold D S
      ring

def fetch (e : Fin n ↪ K) : K → Option (Fin n) :=
  Function.extend e some (fun _ => none)

def letter (x : Choice n) (i : Option (Fin n)) : V := i.elim (false,false) x

def readSign (y : Cut n) (i : Option (Fin n)) (v : V) : ℝ :=
  i.elim 0 (fun t => sgn (y t v))

def padded (e : Fin n ↪ K) (x : Choice n) (y : Cut n) (t : K) : ℝ :=
  readSign y (fetch e t) (letter x (fetch e t))

omit [Field K] [Fintype K] in
lemma padded_eq (e : Fin n ↪ K) (x : Choice n) (y : Cut n) (i : Fin n) :
    padded e x y (e i) = sgn (selected x y i) := by
  rw [padded,fetch,e.injective.extend_apply]
  rfl

omit [Field K] [Fintype K] in
lemma padded_zero (e : Fin n ↪ K) (x : Choice n) (y : Cut n) (t : K) (ht : t ∉ Set.range e) :
    padded e x y t = 0 := by
  rw [padded,fetch,Function.extend_apply' _ _ _ ht]
  rfl

omit [Field K] in
lemma padded_sum (e : Fin n ↪ K) (x : Choice n) (y : Cut n) :
    (∑ t, padded e x y t) = ∑ i, sgn (selected x y i) :=
  (Fintype.sum_of_injective _ e.injective _ _ (padded_zero e x y)
    (fun i => (padded_eq e x y i).symm)).symm

omit [Field K] in
lemma padded_sq (e : Fin n ↪ K) (x : Choice n) (y : Cut n) :
    (∑ t, padded e x y t * padded e x y t) = (n:ℝ) := by
  calc
    _ = ∑ _ : Fin n, (1:ℝ) := by
      symm
      refine Fintype.sum_of_injective _ e.injective _ _ ?_ ?_
      · intro t ht; simp [padded_zero e x y t ht]
      · intro i; rw [padded_eq,sgn_square]
    _ = _ := by simp


def block (e : Fin n ↪ K) (w : Fin d ↪ K) (r : K × K) (i : Fin d) : Option (Fin n) :=
  fetch e (sample r (w i))

def localChoice (e : Fin n ↪ K) (w : Fin d ↪ K) (r : K × K) (x : Choice n) : Choice d :=
  fun i => letter x (block e w r i)

def localSquare (e : Fin n ↪ K) (w : Fin d ↪ K) (r : K × K) (v : Choice d) (y : Cut n) : ℝ :=
  (∑ i, readSign y (block e w r i) (v i))^2 / ((d:ℝ)*(d-1))

theorem sampleLP (e : Fin n ↪ K) (w : Fin d ↪ K) (hd : 2 ≤ d)
    (ha : ↑(n%2) + (Fintype.card K : ℝ) * n / (d-1:ℝ) ≤ 4*a) :
    Nonempty (LP n a ((Fintype.card K)^2 * 4^d)) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := by linarith
  have hd₁ : (0:ℝ) < d-1 := by linarith
  let A (x : Choice n) (i : (K × K) × Choice d) : ℝ :=
    if i.2 = localChoice e w i.1 x then 1 else 0
  let B (i : (K × K) × Choice d) (y : Cut n) := localSquare e w i.1 i.2 y
  let c := 4*a - (↑(n%2) + (Fintype.card K : ℝ) * n / (d-1:ℝ))
  have hA (x : Choice n) (i : (K × K) × Choice d) : 0 ≤ A x i := by
    unfold A; split <;> norm_num
  have hB (i : (K × K) × Choice d) (y : Cut n) : 0 ≤ B i y := by
    unfold B localSquare
    exact div_nonneg (sq_nonneg _) (mul_pos hd₀ hd₁).le
  have h (x : Choice n) (y : Cut n) :
      slack a (selected x y) = c + ∑ i, A x i * B i y := by
    rw [Fintype.sum_prod_type]
    simp only [A,B,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    change slack a (selected x y) = c +
      ∑ r : K × K, (∑ i, padded e x y (sample r (w i)))^2 / ((d:ℝ)*(d-1))
    rw [← sum_div,sample_moment,padded_sq,padded_sum]
    unfold slack c
    field_simp
    ring
  have hcard : Fintype.card ((K × K) × Choice d) = (Fintype.card K)^2 * 4^d := by
    simp [Choice,V,sq]
  rw [← hcard]
  exact ofFactors A B c hA hB (sub_nonneg.mpr ha) h

theorem exactLP (n : ℕ) (ha : 0 ≤ a) : Nonempty (LP n a (4^n)) := by
  have hcard : Fintype.card (Choice n) = 4^n := by simp [Choice,V]
  rw [← hcard]
  refine ofFactors (fun x i => if i = x then 1 else 0)
    (fun i y => slack a (selected i y)) 0
    (fun _ _ => by split <;> norm_num)
    (fun _ _ => slack_nonneg ha _) le_rfl ?_
  intro x y
  simp

theorem largeErrorLP (hn : 3 ≤ n) (ha : 4*(n:ℝ) ≤ a) :
    ∃ p d : ℕ, p ≤ 2*n ∧ (d:ℝ) ≤ 3 + 2*u n a ∧
      Nonempty (LP n a (p^2 * 4^d)) := by
  obtain ⟨p,hp,hpn,hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have ha₀ : 0 < a := by linarith
  let d := ⌈(n:ℝ)^2 / a⌉₊ + 2
  have hd : 2 ≤ d := by unfold d; omega
  have hd₀ : (0:ℝ) < d-1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hdlt : (d:ℝ) < (n:ℝ)^2 / a + 3 := by
    unfold d
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^2/a)]
  have hdn : d ≤ n := by
    have hi : (n:ℝ)^2 / a ≤ (n:ℝ)/4 := by
      rw [div_le_iff₀ ha₀]
      nlinarith
    have h : (d:ℝ) < n+1 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast h)
  have hdu : (d:ℝ) ≤ 3 + 2*u n a := by
    have hi : (n:ℝ)^2 / a ≤ 2*u n a := by
      unfold u
      rw [← mul_div_assoc,div_le_div_iff₀ ha₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show n+a ≤ 2*a by linarith) (sq_nonneg (n:ℝ))]
    linarith
  have hb : (n:ℝ)^2 / a ≤ (d:ℝ)-1 := by
    unfold d; push_cast
    linarith [Nat.le_ceil ((n:ℝ)^2/a)]
  rw [div_le_iff₀ ha₀] at hb
  have hp' : (p:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hp₂
  have hpa : (p:ℝ)*n / (d-1:ℝ) ≤ 2*a := by
    rw [div_le_iff₀ hd₀]
    nlinarith
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (ZMod p) by simpa [ZMod.card] using hpn.le)
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card (ZMod p) by
      simpa [ZMod.card] using hdn.trans hpn.le)
  refine ⟨p,d,hp₂,hdu,?_⟩
  have ht : (↑(n%2):ℝ) ≤ 1 := by exact_mod_cast (show n%2 ≤ 1 by omega)
  have hc : ↑(n%2) + (Fintype.card (ZMod p):ℝ) * n / (d-1:ℝ) ≤ 4*a := by
    rw [ZMod.card]; linarith
  simpa only [ZMod.card] using sampleLP e w hd hc

end CliqueLP
