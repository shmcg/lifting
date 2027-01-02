module

public import Lifting.PHCC.Geometry
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Dist

@[expose] public section

/-!
# A finite concentration bound for independent nonnegative digits

The uniform sample space consists of all functions from Fin M to Ω.
The inequality a² ≤ P a keeps the mean in the exponent, which matters
when only a small fraction of positions have a nonzero digit.
-/

namespace PHCC
open Finset Real

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {M P k : ℕ} {μ t : ℝ}

namespace FiniteTail

/-- The one-sample exponential estimate works for either sign of u. -/
private theorem digit (a : Ω → ℕ) (ha : ∀ i, a i ≤ P)
    (hμ : μ = (∑ i, (a i : ℝ)) / Fintype.card Ω) {u : ℝ} (hu : |u| * P ≤ 1) :
    (∑ i, exp (u * a i)) ≤ (Fintype.card Ω : ℝ) * exp ((u + u^2 * P) * μ) := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  have hsum := (eq_div_iff hcard).mp hμ
  calc
    _ ≤ ∑ i, ((u + u^2 * P) * a i + 1) := by
      refine sum_le_sum fun i _ => ?_
      have hi : (a i : ℝ) ≤ P := by exact_mod_cast ha i
      have hsmall : |u * a i| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ a i)]
        exact (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans hu
      have he := (abs_le.mp (abs_exp_sub_one_sub_id_le hsmall)).2
      have hv := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ u^2 * a i)
      linarith
    _ = (Fintype.card Ω : ℝ) * ((u + u^2 * P) * μ + 1) := by
      rw [sum_add_distrib, ← mul_sum, ← hsum, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _)

/-- The product of the one-sample sums is the sum over all sample sequences. -/
private theorem mgf (a : Ω → ℕ) (ha : ∀ i, a i ≤ P)
    (hμ : μ = (∑ i, (a i : ℝ)) / Fintype.card Ω) {u : ℝ} (hu : |u| * P ≤ 1) :
    (∑ w : Fin M → Ω, exp (u * ((∑ j, (a (w j) : ℝ)) - M * μ))) ≤
      Fintype.card (Fin M → Ω) * exp (M * μ * P * u^2) := by
  calc
    _ = ∑ w : Fin M → Ω, (∏ j, exp (u * a (w j))) / exp (u * (M * μ)) := by
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sub, exp_sub, mul_sum, exp_sum]
    _ = (∑ i, exp (u * a i))^M / exp (u * (M * μ)) := by
      rw [← sum_div, ← Fintype.prod_sum (fun (_ : Fin M) (i : Ω) => exp (u * a i)),
        prod_const, card_univ, Fintype.card_fin]
    _ ≤ ((Fintype.card Ω : ℝ) * exp ((u + u^2 * P) * μ))^M / exp (u * (M * μ)) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sum_nonneg fun _ _ => exp_nonneg _) (digit a ha hμ hu) M)
        (exp_nonneg _)
    _ = _ := by
      rw [mul_pow, ← exp_natCast_mul, mul_div_assoc, ← exp_sub, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow]
      congr 2
      ring

/-- A two-sided indicator is bounded using the positive and negative
exponential moments together. -/
private theorem both (z t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (if t ≤ |z| then (1:ℝ) else 0) * exp (u*t) ≤ exp (u*z) + exp (-u*z) := by
  split
  · rename_i h
    rw [one_mul]
    rcases le_abs.mp h with h | h
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hu)).trans
        (le_add_of_nonneg_right (exp_nonneg _))
    · rw [neg_mul, ← mul_neg]
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hu)).trans
        (le_add_of_nonneg_left (exp_nonneg _))
  · rw [zero_mul]
    exact add_nonneg (exp_nonneg _) (exp_nonneg _)

/-- A finite exponential-moment bound at any admissible positive parameter. -/
private theorem chernoff (a : Ω → ℕ) (ha : ∀ i, a i ≤ P)
    (hμ : μ = (∑ i, (a i : ℝ)) / Fintype.card Ω) (t : ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hub : u * P ≤ 1) :
    (∑ w : Fin M → Ω,
      if t ≤ |(∑ j, (a (w j) : ℝ)) - M * μ| then (1:ℝ) else 0) /
      Fintype.card (Fin M → Ω) ≤ 2 * exp (M * μ * P * u^2 - u*t) := by
  let z (w : Fin M → Ω) := (∑ j, (a (w j) : ℝ)) - M * μ
  let N := (Fintype.card (Fin M → Ω) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have plus := mgf (M := M) a ha hμ (u := u) (by rwa [abs_of_nonneg hu])
  have minus := mgf (M := M) a ha hμ (u := -u) (by rwa [abs_neg, abs_of_nonneg hu])
  rw [neg_sq] at minus
  have hs := sum_le_sum (s := univ) fun w _ => both (z w) t hu
  rw [← sum_mul, sum_add_distrib] at hs
  rw [div_le_iff₀ hN]
  apply le_of_mul_le_mul_right _ (exp_pos (u*t))
  refine (hs.trans (add_le_add plus minus)).trans_eq ?_
  rw [exp_sub]
  field_simp
  ring

end FiniteTail

/-- Two-sided concentration for independent uniform draws, with replacement.
The effective variance scale is bounded by P times the expected total. -/
theorem finite_tail (a : Ω → ℕ) (ha : ∀ i, a i ≤ P) (hp : 0 < P) (hm : 0 < M)
    (hμ : μ = (∑ i, (a i : ℝ)) / Fintype.card Ω) (ht : 0 < t) :
    ((∑ w : Fin M → Ω,
      if t ≤ |(∑ j, (a (w j) : ℝ)) - M * μ| then 1 else 0 : ℕ) : ℝ) /
      Fintype.card (Fin M → Ω) ≤ 2 * exp (-(t^2 / (4 * P * (M * μ + t)))) := by
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hmμ : 0 ≤ M * μ := mul_nonneg (Nat.cast_nonneg _) hμ0
  have hpos : 0 < M * μ + t := add_pos_of_nonneg_of_pos hmμ ht
  let u := t / (2 * P * (M * μ + t))
  have hu : 0 < u := by unfold u; positivity
  have hub : u * P ≤ 1 := by
    unfold u
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right
      (show t ≤ 2 * (M * μ + t) by linarith) (Nat.cast_nonneg P : (0:ℝ) ≤ P)
    linarith
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine (FiniteTail.chernoff a ha hμ t hu.le hub).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply exp_le_exp.mpr
  calc
    _ ≤ (M * μ + t) * P * u^2 - u*t := by
      exact sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right ht.le) (Nat.cast_nonneg _)) (sq_nonneg u)) le_rfl
    _ = _ := by unfold u; field_simp; ring

/-- A convenient integer error budget. The number of bad samples times 2^k
does not exceed the size of the complete finite sample space. -/
theorem finite_tail_binary (a : Ω → ℕ) (ha : ∀ i, a i ≤ P) (hp : 0 < P) (hm : 0 < M)
    (hμ : μ = (∑ i, (a i : ℝ)) / Fintype.card Ω) (ht : 0 < t)
    (hk : 4 * (P:ℝ) * (M * μ + t) * ((k:ℝ)+1) ≤ t^2) :
    2^k * (∑ w : Fin M → Ω,
      if t ≤ |(∑ j, (a (w j) : ℝ)) - M * μ| then 1 else 0) ≤
        Fintype.card (Fin M → Ω) := by
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hpow : (2:ℝ)^(k+1) ≤ exp (t^2 / (4 * P * (M * μ + t))) := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) h2 (k+1)).trans ?_
    rw [← exp_natCast_mul, exp_le_exp, mul_one, Nat.cast_add, Nat.cast_one,
      le_div_iff₀ (by positivity), mul_comm]
    exact hk
  have hexp : 2 * exp (-(t^2 / (4 * P * (M * μ + t)))) ≤ 1 / (2:ℝ)^k := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity),
      one_mul, ← pow_succ']
    exact hpow
  have h := (finite_tail a ha hp hm hμ ht).trans hexp
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at h
  exact_mod_cast h

end PHCC

/-!
# Concentration for the rank argument

The sampling lemma chooses one list of coordinates for an entire matrix
by averaging over lists drawn with replacement. The overlap estimate counts
pairs of Boolean words by identifying them with words in a four-letter alphabet.
-/

namespace PHCC
open Finset

namespace RankSample

private theorem cast_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a:ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

private theorem scaled_dist {n : ℕ} (hn : 0 < n) (M A B : ℕ) :
    (Nat.dist (n*A) (M*B) : ℝ) =
      (n:ℝ) * |(A:ℝ) - (M:ℝ) * ((B:ℝ)/n)| := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he : (n:ℝ)*A - M*B = n * ((A:ℝ) - (M:ℝ)*((B:ℝ)/n)) := by
    field_simp
  rw [cast_dist, Nat.cast_mul, Nat.cast_mul, he, abs_mul, abs_of_nonneg hn'.le]

/-- A crude upper bound suffices for the variance in the sampling step. -/
private theorem sample_budget {p M n k R : ℕ} {μ : ℝ} (hμ : μ ≤ p)
    (hmn : M ≤ n) (hk : 1 ≤ k) (hR : 0 < R) (hR' : n*k < (R+1)*(R+1))
    (hsmall : 16*R ≤ M) :
    4 * (p:ℝ) * (M * μ + ((16*p*R:ℕ):ℝ)) * (((k+2:ℕ):ℝ)+1) ≤
      ((16*p*R:ℕ):ℝ)^2 := by
  have hnk : n*k ≤ (2*R)*(2*R) :=
    hR'.le.trans (Nat.mul_le_mul (by omega) (by omega))
  have hM : M*(k+2+1) ≤ 16*(R*R) := by
    calc
      _ ≤ n*(4*k) := Nat.mul_le_mul hmn (by omega)
      _ = 4*(n*k) := by ring
      _ ≤ 4*((2*R)*(2*R)) := Nat.mul_le_mul_left _ hnk
      _ = _ := by ring
  have hnat : 4*p*(M*p+M*p)*(k+2+1) ≤ (16*p*R)^2 := by
    calc
      _ = 8*p^2*(M*(k+2+1)) := by ring
      _ ≤ 8*p^2*(16*(R*R)) := Nat.mul_le_mul_left _ hM
      _ ≤ _ := by ring_nf; omega
  have hT : 16*p*R ≤ M*p := by
    rw [show 16*p*R = 16*R*p by ring]
    exact Nat.mul_le_mul_right _ hsmall
  have hcap : (M:ℝ) * μ + ((16*p*R:ℕ):ℝ) ≤ (M:ℝ)*p + M*p :=
    add_le_add (mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg _)) (by exact_mod_cast hT)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by positivity))
    (by positivity)).trans ?_
  exact_mod_cast hnat

private theorem sample_point {n p M q k : ℕ} (a : Fin n → ℕ) (ha : ∀ i, a i < p)
    (hm : 0 < M) (hmn : M ≤ n) (hmn' : n ≤ 512*M) (hk : 1 ≤ k)
    (hq : 2^14*p*Nat.sqrt (n*k) ≤ q) :
    2^(k+2) * (∑ σ : Fin M → Fin n,
      if 2 * Nat.dist (n * ∑ i, a (σ i)) (M * ∑ i, a i) < M*q then 0 else 1) ≤
      Fintype.card (Fin M → Fin n) := by
  have hn : 0 < n := hm.trans_le hmn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) (ha ⟨0, hn⟩)
  let R := Nat.sqrt (n*k)
  let T := 16*p*R
  have hR : 0 < R := Nat.le_sqrt.mpr (show 1*1 ≤ n*k by exact Nat.mul_pos hn hk)
  have hcap : 2*(n*T) ≤ M*q := by
    calc
      _ ≤ 2*((512*M)*T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmn')
      _ = M*(2^14*p*R) := by unfold T; ring
      _ ≤ M*q := Nat.mul_le_mul_left _ hq
  have hall : (∑ i, a i) ≤ n*p := by
    refine (sum_le_sum (s := univ) fun i _ => (ha i).le).trans ?_
    simp
  by_cases hsmall : 16*R ≤ M
  · let μ := (∑ i, (a i:ℝ)) / Fintype.card (Fin n)
    have hμ : μ ≤ p := by
      unfold μ
      rw [Fintype.card_fin, div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast hall
    have hT : (0:ℝ) < T := by unfold T; positivity
    have htail := finite_tail_binary a (fun i => (ha i).le) hp hm (μ := μ) rfl hT
      (sample_budget hμ hmn hk hR (Nat.lt_succ_sqrt _) hsmall)
    refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) htail
    intro σ _
    split
    · exact Nat.zero_le _
    · rename_i hbad
      have hd : n*T ≤ Nat.dist (n * ∑ i, a (σ i)) (M * ∑ i, a i) := by omega
      have he := Nat.cast_le (α := ℝ) |>.mpr hd
      rw [Nat.cast_mul, scaled_dist hn, Nat.cast_sum, Nat.cast_sum] at he
      have htail' := le_of_mul_le_mul_left he (by positivity : (0:ℝ) < n)
      unfold μ
      rw [Fintype.card_fin, ite_eq_left htail']
  · have hT : n*(M*p) < n*T := by
      apply Nat.mul_lt_mul_of_pos_left _ hn
      unfold T
      rw [show 16*p*R = 16*R*p by ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    have he (σ : Fin M → Fin n) :
        2 * Nat.dist (n * ∑ i, a (σ i)) (M * ∑ i, a i) < M*q := by
      have hs : (∑ i, a (σ i)) ≤ M*p := by
        refine (sum_le_sum (s := univ) fun i _ => (ha (σ i)).le).trans ?_
        simp
      have hx := Nat.mul_le_mul_left n hs
      have hy := Nat.mul_le_mul_left M hall
      rw [show M*(n*p) = n*(M*p) by ring] at hy
      unfold Nat.dist
      omega
    simp [he]

end RankSample

/-- One sample list works on all but a small fraction of matrix entries.
The list is chosen once, independently of the row and column. -/
theorem rank_sample {X Y : Type} [Fintype X] [Fintype Y] {n p M q k : ℕ}
    (V : Fin n → X → Y → ℕ) (hv : ∀ i x y, V i x y < p)
    (hm : 0 < M) (hmn : M ≤ n) (hmn' : n ≤ 512*M) (hk : 1 ≤ k)
    (hq : 2^14*p*Nat.sqrt (n*k) ≤ q) :
    ∃ σ : Fin M → Fin n, 2^(k+2) * (∑ z : X × Y,
      if 2 * Nat.dist (n * ∑ i, V (σ i) z.1 z.2) (M * ∑ i, V i z.1 z.2) < M*q
        then 0 else 1) ≤ Fintype.card (X × Y) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hm.trans_le hmn⟩⟩
  let bad (σ : Fin M → Fin n) (z : X × Y) :=
    if 2 * Nat.dist (n * ∑ i, V (σ i) z.1 z.2) (M * ∑ i, V i z.1 z.2) < M*q
      then 0 else 1
  have h (z : X × Y) :
      2^(k+2) * (∑ σ, bad σ z) ≤ Fintype.card (Fin M → Fin n) :=
    RankSample.sample_point (fun i => V i z.1 z.2) (fun i => hv i z.1 z.2)
      hm hmn hmn' hk hq
  have hsum : (∑ σ, 2^(k+2) * ∑ z, bad σ z) ≤
      ∑ _σ : Fin M → Fin n, Fintype.card (X × Y) := by
    rw [← mul_sum, sum_comm, mul_sum]
    refine (sum_le_sum (s := univ) fun z _ => h z).trans_eq ?_
    simp [mul_comm]
  obtain ⟨σ, _, hσ⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨σ, hσ⟩

/-- A uniform pair of words has overlap concentrated around m/4.
Scaling by four makes the event an integer comparison without rounding. -/
theorem overlap_tail {m k L : ℕ} (hm : 4*L ≤ m) (hk : 64*m*(k+1) ≤ L^2)
    (hL : 1 ≤ L) :
    2^k * (∑ z : Bits m × Bits m,
      if Nat.dist (4*bitOverlap z.1 z.2) m ≤ 4*L then 0 else 1) ≤
      Fintype.card (Bits m × Bits m) := by
  let a (z : Bool × Bool) := 4 * (z.1 && z.2).toNat
  have ha : ∀ z, a z ≤ 4 := by
    rintro ⟨x,y⟩
    cases x <;> cases y <;> decide
  have hμ : (1:ℝ) = (∑ z, (a z : ℝ)) / Fintype.card (Bool × Bool) := by
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, a]
  have hnat : 4*4*(m*1+4*L)*(k+1) ≤ (4*L)^2 := by
    calc
      _ ≤ 4*4*(m+m)*(k+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ 64*m*(k+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ L^2 := hk
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
  have htail := finite_tail_binary (k := k) a ha (by decide) (by omega : 0 < m) hμ
    (by positivity : (0:ℝ) < ((4*L:ℕ):ℝ)) (by exact_mod_cast hnat)
  let e : (Fin m → Bool × Bool) ≃ Bits m × Bits m :=
    Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Bool) (fun _ => Bool)
  rw [← Equiv.sum_comp e, ← Fintype.card_congr e]
  refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum ?_)) htail
  intro w _
  split
  · exact Nat.zero_le _
  · rename_i hbad
    have hd : 4*L ≤ Nat.dist (4*bitOverlap (e w).1 (e w).2) m := by omega
    have he := Nat.cast_le (α := ℝ) |>.mpr hd
    have hsum : (∑ j, (a (w j) : ℝ)) = ((4*bitOverlap (e w).1 (e w).2:ℕ):ℝ) := by
      rw [← Nat.cast_sum, bitOverlap, mul_sum]
      rfl
    rw [RankSample.cast_dist] at he
    rw [hsum, mul_one, ite_eq_left he]

end PHCC
