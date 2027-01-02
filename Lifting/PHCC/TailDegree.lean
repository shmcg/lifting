module

public import Lifting.PHCC.CarryRank
public import Lifting.PHCC.GapTest
public import Lifting.PHCC.TailEstimate

@[expose] public section

/-!
# Simultaneous low-weight indicators

On each input a single finite random seed computes all indicators of the
weights below t, with error at most 2^(-k). The degree bound is independent
of the ambient number of variables.

For a large cutoff, sample n/64 + 1 positions with replacement and recurse
with cutoff t/16. An exact residue and the scaled sample count identify
the integer count near the lower tail. At high weight the sample rejects
every candidate. For a small cutoff a polynomial gap test suffices in
place of sampling.
-/
namespace PHCC
namespace TailDegree

open Finset
variable {p n k t d : ℕ}

private abbrev wt (x : Bits n) := ∑ i, (x i).toNat
private abbrev Good (P : ℕ → Bits n → ZMod p) (x : Bits n) (t : ℕ) :=
  ∀ j : Fin t, P j.val x = if wt x = j.val then 1 else 0

private abbrev Solution (p n t k d : ℕ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → ℕ → Bits n → ZMod p),
    (∀ w j, Deg d (P w j)) ∧
    ∀ x, 2^k * (∑ w, if Good (P w) x t then 0 else 1) ≤ Fintype.card Ω

private def cost (p t k : ℕ) := 1000000000*p^2*(Nat.sqrt (t*k)+k)

private theorem near_equal {a b q r c : ℕ} (hq : 2*r < q)
    (ha : a ≤ c+r) (ha' : c ≤ a+r) (hb : b ≤ c+r) (hb' : c ≤ b+r)
    (he : a % q = b % q) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have hd := (Nat.modEq_iff_dvd' h.le).mp he
    have hl := Nat.le_of_dvd (by omega : 0 < b-a) hd
    omega
  · exact h
  · have hd := (Nat.modEq_iff_dvd' h.le).mp he.symm
    have hl := Nat.le_of_dvd (by omega : 0 < a-b) hd
    omega

private abbrev Accurate (v r w t : ℕ) :=
  (w ≤ 2*t ∧ w ≤ 64*v+r ∧ 64*v ≤ w+r) ∨ (t ≤ w ∧ t+r ≤ 64*v)

/-- The sample count v selects an interval about 64v. An exact residue
in this interval pins down the weight, provided the proposed j is small. -/
private theorem decode {v w j q r : ℕ} (ht : 128 ≤ t) (hr : 4*r ≤ t)
    (hq : 2*r < q) (hj : j < t) (h : Accurate v r w t) :
    (w % q = j % q ∧ v < t/16 ∧ j ≤ 64*v+r ∧ 64*v ≤ j+r) ↔ w = j := by
  rcases h with ⟨_, h₁, h₂⟩ | ⟨_, _⟩
  · constructor
    · rintro ⟨he, _, h₃, h₄⟩
      exact near_equal hq h₁ h₂ h₃ h₄ he
    · rintro rfl
      exact ⟨rfl, by omega, h₁, h₂⟩
  · omega

private abbrev Window (r j i : ℕ) := j ≤ 64*i+r ∧ 64*i ≤ j+r

/-- The sum over the selected window is a linear operation on the
truncated indicators from the smaller instance. -/
private theorem sum_in_window (P : ℕ → Bits n → ZMod p) (x : Bits n)
    (h : Good P x t) (r j : ℕ) :
    (∑ i : Fin t, if Window r j i.val then P i.val x else 0) =
      if wt x < t ∧ Window r j (wt x) then 1 else 0 := by
  by_cases hx : wt x < t
  · let i₀ : Fin t := ⟨_,hx⟩
    rw [sum_eq_single_of_mem i₀ (mem_univ _), h i₀]
    · simp [i₀, hx]
    · intro i _ hi
      have hne : wt x ≠ i.val := fun he => hi (Fin.ext he.symm)
      simp [h i, hne]
  · rw [sum_eq_zero]
    · simp [hx]
    · intro i _
      have hne : wt x ≠ i.val := by omega
      simp [h i, hne]

private def refineCount {m : ℕ} (t r a : ℕ) (P : ℕ → Bits m → ZMod p)
    (e : Fin m → Fin n) (j : ℕ) (x : Bits n) : ZMod p :=
  (if wt x % p^a = j % p^a then 1 else 0) *
    ∑ i : Fin (t/16), if Window r j i.val then P i.val (fun l => x (e l)) else 0

private theorem refine_degree [Fact p.Prime] {m : ℕ} (t r a : ℕ)
    (P : ℕ → Bits m → ZMod p) (h : ∀ i, Deg d (P i)) (e : Fin m → Fin n) (j : ℕ) :
    Deg (p^a+d) (refineCount t r a P e j) := by
  refine Deg.mul (deg_mod_indicator p n a j)
    (Deg.sum (fun (i : Fin (t/16)) (x : Bits n) =>
      if Window r j i.val then P i.val (fun l => x (e l)) else 0) ?_)
  intro i
  by_cases hi : Window r j i.val
  · simpa only [ite_eq_left hi] using (h i.val).rename e
  · simpa only [ite_eq_right hi] using
      (Deg.mono (Nat.zero_le d) (Deg.const (n := n) (0 : ZMod p)))

private theorem refine_good {m r a : ℕ} (ht : 128 ≤ t) (hr : 4*r ≤ t) (hq : 2*r < p^a)
    (P : ℕ → Bits m → ZMod p) (e : Fin m → Fin n) (x : Bits n)
    (he : Accurate (wt (fun i => x (e i))) r (wt x) t)
    (hp : Good P (fun i => x (e i)) (t/16)) : Good (refineCount t r a P e) x t := by
  intro j
  rw [refineCount, sum_in_window P _ hp]
  have heq := decode ht hr hq j.isLt he
  unfold Window
  by_cases heq' : wt x % p^a = j.val % p^a <;> simp [← heq, heq']

/-- If the first seed succeeds and the second succeeds conditionally on
the first, the output succeeds. The conditional bound is uniform. -/
private theorem combine_errors {A B : Type} [Fintype A] [Fintype B]
    (E : A → ℕ) (F : A → B → ℕ) (G : A × B → ℕ)
    (hE : 2^(k+1)*(∑ i, E i) ≤ Fintype.card A)
    (hF : ∀ i, 2^(k+1)*(∑ j, F i j) ≤ Fintype.card B)
    (hG : ∀ i j, G (i,j) ≤ E i + F i j) :
    2^k * (∑ w, G w) ≤ Fintype.card (A × B) := by
  have hf := sum_le_sum (s := univ) fun i _ => hF i
  rw [← mul_sum, sum_const, card_univ, smul_eq_mul] at hf
  have he := Nat.mul_le_mul_left (Fintype.card B) hE
  rw [Nat.mul_left_comm, Nat.mul_comm (Fintype.card B) (Fintype.card A)] at he
  have hg := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => hG i j
  simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← mul_sum] at hg
  have hx := Nat.mul_le_mul_left (2^(k+1)) hg
  rw [Nat.mul_add] at hx
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  rw [pow_succ', Nat.mul_assoc] at hx
  rw [pow_succ'] at he hf
  omega

private theorem step_cost [Fact p.Prime] (hk : 1 ≤ k) (ht : 4194304*k < t)
    {q : ℕ} (hq : q ≤ p*(2*(256*(Nat.sqrt (t*k)+k))+1)) :
    q + cost p (t/16) (k+1) ≤ cost p t k := by
  let B := Nat.sqrt (t*k)+k
  have hpp : p ≤ p^2 := Nat.le_self_pow (by decide) _
  have h₁ : q ≤ 513*p^2*B := by
    refine hq.trans ?_
    have h' : 2*(256*(Nat.sqrt (t*k)+k))+1 ≤ 513*B := by unfold B; omega
    exact (Nat.mul_le_mul hpp h').trans (by ring_nf; exact le_rfl)
  have h₂ := Nat.mul_le_mul_left (1000000000*p^2) (tail_shrink hk ht)
  unfold cost
  unfold B at h₁
  nlinarith only [h₁, h₂, Nat.zero_le (p^2*(Nat.sqrt (t*k)+k))]

private theorem base_cost [Fact p.Prime] (hk : 1 ≤ k) (ht : t ≤ 4194304*k)
    {q : ℕ} (hq : q ≤ p*(64*(t+1+k)+1)) :
    q + 64*p^2*(t+1+k) ≤ cost p t k := by
  have hpp : p ≤ p^2 := Nat.le_self_pow (by decide) _
  have h₁ := hq.trans (Nat.mul_le_mul_right _ hpp)
  have h₂ := Nat.mul_le_mul_left (p^2) (by omega : t+1+k ≤ 4194306*k)
  have h₃ := Nat.mul_le_mul_left (p^2) hk
  unfold cost
  nlinarith only [h₁, h₂, h₃, Nat.zero_le (p^2*Nat.sqrt (t*k)), Nat.zero_le (p^2*k)]

private theorem zero_length (p t k : ℕ) : Solution p 0 t k (cost p t k) := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ j _ => if 0 = j then 1 else 0,
    fun _ j => Deg.mono (Nat.zero_le _) (Deg.const _), ?_⟩
  intro x
  have h : wt x = 0 := by simp [wt]
  simp [Good, h]

private theorem step [Fact p.Prime] (hn : 0 < n) (hk : 1 ≤ k) (ht : 4194304*k < t)
    (ih : Solution p (n/64+1) (t/16) (k+1) (cost p (t/16) (k+1))) :
    Solution p n t k (cost p t k) := by
  let r := 256*(Nat.sqrt (t*k)+k)
  have hr : 4*r ≤ t := by unfold r; have := tail_radius hk ht; omega
  obtain ⟨a,hq,hq'⟩ := prime_cover p (2*r) Fact.out
  obtain ⟨Ω,hΩ,hne,P,hP,herr⟩ := ih
  let M := n/64+1
  let A := Fin M → Fin n
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Q := fun w : A × Ω => refineCount t r a (P w.2) w.1
  refine ⟨A × Ω, inferInstance, inferInstance, Q, ?_, ?_⟩
  · intro w j
    exact Deg.mono (step_cost hk ht hq') (refine_degree _ _ _ _ (hP w.2) _ _)
  · intro x
    let sample := fun (e : A) (i : Fin M) => x (e i)
    let E := fun e : A => if Accurate (wt (sample e)) r (wt x) t then 0 else 1
    let B := fun (e : A) w => if Good (P w) (sample e) (t/16) then 0 else 1
    have hE : 2^(k+1)*(∑ e, E e) ≤ Fintype.card A := tail_estimate hn hk ht x
    refine combine_errors E B (fun w => if Good (Q w) x t then 0 else 1) hE
      (fun i => herr (sample i)) ?_
    intro e w
    by_cases he : Accurate (wt (sample e)) r (wt x) t
    · by_cases he' : Good (P w) (sample e) (t/16)
      · have hg : Good (Q (e,w)) x t := refine_good (by omega) hr hq _ e x he he'
        rw [ite_eq_left hg]
        exact Nat.zero_le _
      · unfold B
        rw [ite_eq_right he']
        split <;> omega
    · unfold E
      rw [ite_eq_right he]
      split <;> omega

private theorem base [Fact p.Prime] (n : ℕ) (hk : 1 ≤ k) (ht : t ≤ 4194304*k) :
    Solution p n t k (cost p t k) := by
  let m := 64*(t+1+k)
  obtain ⟨a,hq,hq'⟩ := prime_cover p m Fact.out
  obtain ⟨Ω,hΩ,hne,P,hP,haccept,hreject⟩ := tail_guard p n (t+1) k (by omega) hk
  let Q := fun (w : Ω) (j : ℕ) (x : Bits n) =>
    (if wt x % p^a = j % p^a then 1 else 0) * P w x
  refine ⟨Ω,hΩ,hne,Q,?_,?_⟩
  · intro w j
    exact Deg.mono (base_cost hk ht hq') (Deg.mul (deg_mod_indicator p n a j) (hP w))
  · intro x
    have htm : t < m := by unfold m; omega
    by_cases hm : wt x < m
    · have good (w : Ω) : Good (Q w) x t := by
        intro j
        unfold Q
        rw [Nat.mod_eq_of_lt (by omega : wt x < p^a),
          Nat.mod_eq_of_lt (by omega : j.val < p^a)]
        by_cases hj : wt x = j.val
        · simp [hj, haccept x (show wt x < t+1 by omega) w]
        · simp [hj]
      simp only [ite_eq_left (good _), sum_const_zero, mul_zero, Nat.zero_le]
    · refine (Nat.mul_le_mul_left _ (sum_le_sum ?_)).trans
        (hreject x (show m ≤ wt x by omega))
      intro w _
      by_cases hw : P w x = 0
      · have hgood : Good (Q w) x t := by
          intro j
          have hne : wt x ≠ j.val := by omega
          simp [Q, hw, hne]
        rw [ite_eq_left hgood]
        exact Nat.zero_le _
      · rw [ite_eq_right hw]
        split <;> omega

private theorem solve (p : ℕ) [Fact p.Prime] (n t k : ℕ) (hk : 1 ≤ k) :
    Solution p n t k (cost p t k) := by
  by_cases hn : n = 0
  · subst n
    exact zero_length _ _ _
  by_cases ht : t ≤ 4194304*k
  · exact base n hk ht
  · exact step (by omega) hk (by omega) (solve p (n/64+1) (t/16) (k+1) (by omega))
termination_by t
decreasing_by omega

end TailDegree

/-- Uniform finite random polynomials computing all weight indicators below
t simultaneously. The integer square root is rounded down. -/
theorem tail_degree (p : ℕ) [Fact p.Prime] :
    ∃ C : ℕ, ∀ (n t k : ℕ), 1 ≤ k →
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → ℕ → Bits n → ZMod p),
        (∀ w j, Deg (C*(Nat.sqrt (t*k)+k)) (P w j)) ∧
        ∀ x, 2^k * (∑ w, if ∀ j : Fin t, P w j.val x =
          (if (∑ i, (x i).toNat) = j.val then 1 else 0) then 0 else 1) ≤ Fintype.card Ω :=
  ⟨1000000000*p^2, TailDegree.solve p⟩

end PHCC

/-!
# Probabilistic degree from a central prime-power period

Use exact residue indicators for the periodic part. Correct the two tails
using the same random seed on the input and its complement. In an overlap,
only the lower tail supplies the correction. This convention covers an
empty middle interval as well as a trim of zero.
-/

namespace PHCC

open Finset

/-- Finite uniform pointwise probabilistic degree, with error at most 2^(-k). -/
def PDegreeAt (p : ℕ) [Fact p.Prime] {n : ℕ} (d k : ℕ) (f : Bits n → Bool) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
    (∀ w, Deg d (P w)) ∧
    ∀ x, 2^k * (∑ w, if P w x = ((f x).toNat : ZMod p) then 0 else 1) ≤ Fintype.card Ω

theorem PDegreeAt.mono {p n d k d' k' : ℕ} [Fact p.Prime] {f : Bits n → Bool}
    (h : PDegreeAt p d k f) (hd : d ≤ d') (hk : k' ≤ k) : PDegreeAt p d' k' f := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  exact ⟨Ω,hΩ,hne,P,fun w => Deg.mono hd (hP w),
    fun x => (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)).trans (he x)⟩

/-- Restriction to a single residue class divides the period by the stride. -/
theorem Central.stride {F : ℕ → Bool} {n t s q r : ℕ}
    (h : Central F n t (s*q)) (hr : r < s) (hs : 0 < s) (ht : 0 < t) :
    Central (fun w => F (r+s*w)) ((n-r)/s) t q := by
  intro j hj hj'
  have ha := (Nat.le_div_iff_mul_le hs).mp hj'
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add] at ha
  have hb : t ≤ s*t := Nat.le_mul_of_pos_left t hs
  have hc : j ≤ s*j := Nat.le_mul_of_pos_left j (Nat.zero_lt_of_lt hr)
  dsimp only
  rw [Nat.mul_add, ← Nat.add_assoc]
  exact h (r+s*j) (by omega) (by omega)

/-- Substituting the complement of every input preserves the degree bound. -/
theorem Deg.complement {n d : ℕ} {K : Type} [CommRing K] {f : Bits n → K}
    (h : Deg d f) : Deg d (fun x : Bits n => f (fun i => !(x i))) := by
  induction h with
  | const c => exact Deg.const c
  | var i =>
    have hl := Deg.mul (Deg.const (-1:K)) (Deg.var i)
    rw [zero_add] at hl
    convert Deg.add (Deg.mono (Nat.zero_le 1) (Deg.const (1:K))) hl using 1
    funext x
    cases hi : x i <;> simp [hi]
  | add _ _ h₁ h₂ => exact Deg.add h₁ h₂
  | mul _ _ h₁ h₂ => exact Deg.mul h₁ h₂
  | mono h _ ih => exact Deg.mono h ih

namespace AssembleDegree

variable {n t q d p : ℕ}

private abbrev wt (x : Bits n) := ∑ i, (x i).toNat
private abbrev flip (x : Bits n) : Bits n := fun i => !(x i)

private lemma wt_flip (x : Bits n) : wt x + wt (flip x) = n := by
  have hb (b : Bool) : b.toNat + (!b).toNat = 1 := by cases b <;> rfl
  simp only [wt, flip, ← sum_add_distrib, hb, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

private lemma central_forward {F : ℕ → Bool} (hc : Central F n t q)
    {i j : ℕ} (hi : t ≤ i) (hj : j+t ≤ n) (hle : i ≤ j)
    (hm : i ≡ j [MOD q]) : F i = F j := by
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hle).mp hm
  have he : j = i + q*u := by omega
  rw [he] at hj ⊢
  clear hu he hm hle
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, ← add_assoc] at hj ⊢
    exact (ih (by omega)).trans (hc _ (by omega) hj)

/-- Choose one value per residue, including residues absent from the middle. -/
private lemma table {F : ℕ → Bool} (hc : Central F n t q) :
    ∃ H : ℕ → Bool, ∀ i, t ≤ i → i+t ≤ n → F i = H (i%q) := by
  classical
  refine ⟨fun r => decide (∃ j, t ≤ j ∧ j+t ≤ n ∧ j%q = r ∧ F j = true), ?_⟩
  intro i hi hi'
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · exact fun h => ⟨i,hi,hi',rfl,h⟩
  · rintro ⟨j,hj,hj',he,hF⟩
    apply Eq.trans _ hF
    rcases le_total i j with hij | hji
    · exact central_forward hc hi hj' hij he.symm
    · exact (central_forward hc hj hi' hji he).symm

private def combine (t : ℕ) (L : ℕ → ZMod p) (P : ℕ → Bits n → ZMod p)
    (x : Bits n) : ZMod p := ∑ j : Fin t, L j.val * P j.val x

private lemma combine_deg (t : ℕ) (L : ℕ → ZMod p) (P : ℕ → Bits n → ZMod p)
    (hp : ∀ j, Deg d (P j)) : Deg d (combine t L P) := by
  apply Deg.sum (fun j : Fin t => fun x => L j.val * P j.val x)
  intro j
  simpa only [zero_add] using Deg.mul (Deg.const (L j.val)) (hp j.val)

private lemma combine_eval (t i : ℕ) (L : ℕ → ZMod p) (P : ℕ → Bits n → ZMod p)
    (x : Bits n) (h : ∀ j : Fin t, P j.val x = if i = j.val then 1 else 0) :
    combine t L P x = if i < t then L i else 0 := by
  unfold combine
  by_cases hi : i < t
  · let j₀ : Fin t := ⟨i, hi⟩
    rw [sum_eq_single_of_mem j₀ (mem_univ _), h j₀]
    · simp [j₀, hi]
    · intro j _ hj
      have hne : i ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [h j, hne]
  · rw [sum_eq_zero]
    · simp [hi]
    · intro j _
      have hne : i ≠ j.val := by omega
      simp [h j, hne]

private lemma periodic_deg (p : ℕ) [Fact p.Prime] (n a : ℕ) (H : ℕ → ZMod p) :
    Deg (p^a) (fun x : Bits n => H (wt x % p^a)) := by
  let P (j : ℕ) (x : Bits n) : ZMod p := if wt x % p^a = j % p^a then 1 else 0
  have h := combine_deg (p^a) H P (fun j => deg_mod_indicator p n a j)
  convert h using 1
  funext x
  have hlt := Nat.mod_lt (wt x) (pow_pos (Fact.out : Nat.Prime p).pos a)
  rw [combine_eval (p^a) (wt x % p^a) H P x, ite_eq_left hlt]
  intro j
  unfold P
  rw [Nat.mod_eq_of_lt j.isLt]

private lemma budget {k : ℕ} (hk : 1 ≤ k) (C t q : ℕ) :
    q + C * (Nat.sqrt (t*(k+2)) + (k+2)) ≤
      (5*C+1) * (Nat.sqrt (t*k) + k + q) := by
  have hs : Nat.sqrt (t*(k+2)) ≤ 2*(Nat.sqrt (t*k)+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have hu := Nat.lt_succ_sqrt (t*k)
    simp only [Nat.succ_eq_add_one] at hu
    nlinarith only [hu, Nat.sqrt_le (t*(k+2)), Nat.mul_le_mul_left t hk, Nat.zero_le t]
  have hmul := Nat.mul_le_mul_left C (by omega :
    Nat.sqrt (t*(k+2)) + (k+2) ≤ 5*(Nat.sqrt (t*k) + k + q))
  nlinarith only [hmul, Nat.zero_le (Nat.sqrt (t*k)), Nat.zero_le k]

private abbrev Good (t : ℕ) (P : ℕ → Bits n → ZMod p) (x : Bits n) :=
  ∀ j : Fin t, P j.val x = if wt x = j.val then 1 else 0

/-- The lower tail wins any overlap. This makes the two corrections
disjoint even if the middle contains no weights at all. -/
private lemma assemble {Ω : Type} [Fintype Ω] [Nonempty Ω] [Fact p.Prime]
    (a k : ℕ) (F : ℕ → Bool) (hc : Central F n t (p^a))
    (P : Ω → ℕ → Bits n → ZMod p) (hP : ∀ w j, Deg d (P w j))
    (he : ∀ x, 2^(k+2) * (∑ w, if Good t (P w) x then 0 else 1) ≤ Fintype.card Ω) :
    PDegreeAt p (p^a + d) (k+1) (fun x : Bits n => F (wt x)) := by
  obtain ⟨H, hH⟩ := table hc
  let M (i : ℕ) : ZMod p := ((H i).toNat : ZMod p)
  let L (i : ℕ) : ZMod p := ((F i).toNat : ZMod p) - M (i % p^a)
  let R (i : ℕ) : ZMod p := if t ≤ n-i then L (n-i) else 0
  let Q (w : Ω) (x : Bits n) : ZMod p := M (wt x % p^a) +
    (combine t L (P w) x + combine t R (P w) (flip x))
  have correct (x : Bits n) (w : Ω) (hl : Good t (P w) x) (hr : Good t (P w) (flip x)) :
      Q w x = ((F (wt x)).toNat : ZMod p) := by
    unfold Q
    rw [combine_eval t (wt x) _ _ _ hl, combine_eval t (wt (flip x)) _ _ _ hr]
    have hsum := wt_flip x
    have hz : n - wt (flip x) = wt x := by omega
    by_cases hleft : wt x < t
    · have hR : R (wt (flip x)) = 0 := by simp [R,hz,not_le.mpr hleft]
      simp only [ite_eq_left hleft,hR,ite_self,add_zero,L]
      ring
    · by_cases hright : wt (flip x) < t
      · simp only [ite_eq_right hleft, ite_eq_left hright, zero_add, R, hz,
          ite_eq_left (not_lt.mp hleft), L]
        ring
      · simp only [ite_eq_right hleft, ite_eq_right hright, add_zero]
        rw [hH (wt x) (by omega) (by omega)]
  refine ⟨Ω,inferInstance,inferInstance,Q,?_,?_⟩
  · intro w
    have hl := combine_deg t L (P w) (hP w)
    have hr := (combine_deg t R (P w) (hP w)).complement
    exact Deg.add (Deg.mono (Nat.le_add_right _ _) (periodic_deg p n a M))
      (Deg.mono (Nat.le_add_left _ _) (Deg.add hl hr))
  · intro x
    let bad (z : Bits n) (w : Ω) : ℕ := if Good t (P w) z then 0 else 1
    have h₁ : 2^(k+2) * (∑ w, bad x w) ≤ Fintype.card Ω := he x
    have h₂ : 2^(k+2) * (∑ w, bad (flip x) w) ≤ Fintype.card Ω := he (flip x)
    refine le_trans (b := 2^(k+1) * ∑ w, (bad x w + bad (flip x) w)) ?_ ?_
    · refine Nat.mul_le_mul_left _ (sum_le_sum fun w _ => ?_)
      by_cases hl : Good t (P w) x
      · by_cases hr : Good t (P w) (flip x)
        · rw [ite_eq_left (correct x w hl hr)]
          exact Nat.zero_le _
        · unfold bad
          rw [ite_eq_right hr]
          split <;> omega
      · unfold bad
        rw [ite_eq_right hl]
        split <;> omega
    · rw [sum_add_distrib, mul_add]
      rw [pow_succ, mul_comm _ 2, mul_assoc] at h₁ h₂
      omega

end AssembleDegree

/-- A prime-power period on the trimmed interval gives a pointwise
probabilistic degree bound independent of the ambient input length. -/
theorem central_degree (p : ℕ) [Fact p.Prime] :
    ∃ C : ℕ, ∀ (n t k a : ℕ) (F : ℕ → Bool), 1 ≤ k → Central F n t (p^a) →
      PDegreeAt p (C*(Nat.sqrt (t*k)+k+p^a)) (k+1)
        (fun x : Bits n => F (∑ i, (x i).toNat)) := by
  obtain ⟨C,hC⟩ := tail_degree p
  refine ⟨5*C+1, ?_⟩
  intro n t k a F hk hc
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := hC n t (k+2) (by omega)
  exact (AssembleDegree.assemble a k F hc P hP he).mono
    (AssembleDegree.budget hk C t (p^a)) le_rfl

end PHCC
