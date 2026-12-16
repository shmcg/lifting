/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lifting.AM.UAM.Graph
public import Lifting.AM.UAM.Average

/-!
# Reliability of the noisy split graph
An increasing event on the cube at bias one half has probability
at most the m-th power of its probability at bias s if s^m ≥ 1/2.
-/

@[expose] public section

noncomputable section
namespace UAM
open Finset
open scoped Classical
variable {n c : ℕ}

private lemma sm_avg_cons (f : W (n+1) → ℝ) :
    avg f = (avg (fun X => f (joinBit false X)) + avg (fun X => f (joinBit true X))) / 2 := by
  unfold avg
  rw [sum_joinBit, Fintype.sum_bool]
  have hcard : Fintype.card (W (n+1)) = 2 * Fintype.card (W n) := by
    rw [← Fintype.card_congr (Fin.consEquiv (fun _ : Fin (n+1) => Bool))]
    simp [Fintype.card_prod, W]
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma sm_gate_cons (d b : Bool) (D X : W n) :
    gate (joinBit d D) (joinBit b X) = joinBit (d && b) (gate D X) := by
  funext i
  cases i using Fin.cases <;> simp [gate, joinBit]

private lemma sm_fits_cons {X Y : W n} {b d : Bool} (h : b = true → d = true)
    (hXY : fits X Y) : fits (joinBit b X) (joinBit d Y) := by
  intro i
  cases i using Fin.cases
  · simpa [joinBit] using h
  · rename_i i
    simpa [joinBit] using hXY i

private lemma biased_aux (a : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : 1/2 ≤ s^a) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
    (u^a + v^a) / 2 ≤ (s*v + (1-s)*u)^a := by
  let w := v-u
  have hw : 0 ≤ w := sub_nonneg.mpr huv
  have eq : s*v + (1-s)*u = s*w + u := by dsimp [w]; ring
  rw [eq, show u^a = (0+u)^a by simp, show v^a = (w+u)^a by dsimp [w]; ring]
  rw [add_pow, add_pow, add_pow, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  by_cases h : i = 0
  · subst i
    simp
    linarith
  · rw [zero_pow h, zero_mul, zero_mul, zero_add, mul_pow]
    have hsi : 1/2 ≤ s^i :=
      ha.trans (pow_le_pow_of_le_one hs hs' (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    have hmul := mul_le_mul_of_nonneg_right hsi
      (show 0 ≤ w^i*u^(a-i)*(↑(a.choose i) : ℝ) by positivity)
    linarith

private def indicatorW (F : W n → Prop) (X : W n) : ℝ := if F X then 1 else 0

private lemma indicator_mono {F : W n → Prop}
    (hF : ∀ X Y, fits X Y → F X → F Y)
    (X Y : W n) (h : fits X Y) : indicatorW F X ≤ indicatorW F Y := by
  unfold indicatorW
  split
  · rename_i hX
    simp [hF X Y h hX]
  · split <;> norm_num

private lemma increasing_bias (a : ℕ) (ha : a ≠ 0) (τ : ℝ) (hτ : 0 ≤ τ)
    (hτ' : τ ≤ 1) (hs : 1/2 ≤ (1-τ)^a)
    (F : W n → Prop) (hF : ∀ X Y, fits X Y → F X → F Y) (D : W n) :
    avg (fun X => indicatorW F (gate D X)) ≤ (smooth τ D (indicatorW F))^a := by
  induction n with
  | zero =>
    have eqGate : ∀ X : W 0, gate D X = D := fun X => Subsingleton.elim _ _
    have eqInd : indicatorW F = (fun _ => indicatorW F D) :=
      funext fun X => congrArg _ (Subsingleton.elim X D)
    rw [eqInd, smooth_const]
    simp [avg, W]
    unfold indicatorW
    split <;> simp [ha]
  | succ n ih =>
    obtain ⟨d,T,rfl⟩ : ∃ d : Bool, ∃ T : W n, D = joinBit d T :=
      ⟨D 0, Fin.tail D, (Fin.cons_self_tail D).symm⟩
    let G := fun b (X : W n) => F (joinBit b X)
    have hGb (b : Bool) := ih (G b)
      (fun X Y h => hF _ _ (sm_fits_cons (b := b) (fun h' => h') h)) T
    let u := smooth τ T (indicatorW (G false))
    let v := smooth τ T (indicatorW (G true))
    have hu : 0 ≤ u := (smooth_bound hτ hτ' T (indicatorW (G false))
       (fun X => by unfold indicatorW; split <;> norm_num)).1
    have huv : u ≤ v := by
      apply smooth_mono hτ hτ'
      intro X
      exact indicator_mono hF (joinBit false X) (joinBit true X)
        (sm_fits_cons (fun _ => rfl) (fun _ h => h))
    have hu' : u ≤ (1-τ)*u + τ*v := by nlinarith
    rw [sm_avg_cons, smooth_joinBit]
    simp only [sm_gate_cons]
    cases d
    · change (avg (fun X => indicatorW (G false) (gate T X)) +
          avg (fun X => indicatorW (G false) (gate T X))) / 2 ≤ ((1-τ)*u + τ*v)^a
      rw [show ∀ t : ℝ, (t+t)/2=t from fun t => by ring]
      exact (hGb false).trans (pow_le_pow_left₀ hu hu' _)
    · change (avg (fun X => indicatorW (G false) (gate T X)) +
          avg (fun X => indicatorW (G true) (gate T X))) / 2 ≤ ((1-τ)*v + τ*u)^a
      refine (div_le_div_of_nonneg_right (add_le_add (hGb false) (hGb true))
        (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
      have hstep := biased_aux a (1-τ) (by linarith) (by linarith) hs u v hu huv
      rw [show 1-(1-τ)=τ by ring] at hstep
      exact hstep

private lemma rev_rev (D : W n) : rev (rev D) = D := by
  funext i
  simp [rev]

private lemma smooth_rev (τ : ℝ) (D : W n) (f : W n → ℝ) :
    smooth τ (rev D) f = smooth τ D (fun E => f (rev E)) := by
  let e : W n ≃ W n := ⟨rev, rev, rev_rev, rev_rev⟩
  unfold smooth
  rw [← Equiv.sum_comp e (fun E => noiseWt τ (rev D) E * f E)]
  apply Finset.sum_congr rfl
  intro E _
  change noiseWt τ (rev D) (rev E) * f (rev E) = _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [bitProb, rev]

private lemma tau_bounds (c : ℕ) : 0 ≤ tau c ∧ tau c ≤ 1 := by
  unfold tau
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < 10000*((c:ℝ)+1))]
    have h : (0 : ℝ) ≤ c := by positivity
    linarith

private lemma no_collision (C : Cover n c) (i j : Fin (2^c)) (hij : i ≠ j) (E : W n)
    (hx : coactive C.A i j E) (hy : coactive C.B i j (rev E)) : False := by
  obtain ⟨x,hX,hxi,hxj⟩ := hx
  obtain ⟨y,hY,hyi,hyj⟩ := hy
  have hd : apart x y := by
    intro t hxt
    have he := hX t hxt
    cases hyt : y t
    · rfl
    · simpa [rev,he] using hY t hyt
  exact hij (C.uniq x y hd i j hxi hyi hxj hyj)

private lemma bob_transfer (C : Cover n c) (D : W n) (i j : Fin (2^c)) (hij : i ≠ j) :
    smooth (tau c) D (graph C i j) ≤
      1 - smooth (tau c) (rev D) (indicatorW (coactive C.B i j)) := by
  rw [smooth_rev, ← smooth_const (tau c) D 1, ← smooth_sub]
  apply smooth_mono (tau_bounds c).1 (tau_bounds c).2
  intro E
  simp only [graph, ite_eq_right hij, indicatorW]
  by_cases ha : coactive C.A i j E
  · have hn : ¬coactive C.B i j (rev E) := no_collision C i j hij E ha
    simp [ha, hn]
  · rw [ite_eq_right ha]
    split <;> norm_num

private lemma bias_power (c : ℕ) :
    1/2 ≤ (1-tau c)^(5000*(c+1)) := by
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith [(tau_bounds c).2] : -2 ≤ -tau c) _)
  unfold tau
  push_cast
  field_simp
  linarith

private def badTerm (A : W n → Fin (2^c) → Bool) (D : W n)
    (i j : Fin (2^c)) (X : W n) : ℝ :=
  if smooth (tau c) D (indicatorW (coactive A i j)) < 95/100 then
    indicatorW (coactive A i j) (gate D X)
  else 0

private lemma bad_nonneg (A : W n → Fin (2^c) → Bool) (D : W n)
    (i j : Fin (2^c)) (X : W n) : 0 ≤ badTerm A D i j X := by
  unfold badTerm indicatorW
  split
  · split <;> norm_num
  · exact le_rfl

private lemma bad_avg (A : W n → Fin (2^c) → Bool) (D : W n) (i j : Fin (2^c)) :
    avg (badTerm A D i j) ≤ (1/10000:ℝ)^(c+1) := by
  by_cases h : smooth (tau c) D (indicatorW (coactive A i j)) < 95/100
  · have hmono : ∀ X Y : W n, fits X Y → coactive A i j X → coactive A i j Y := by
      rintro X Y hXY ⟨x,hx,h1,h2⟩
      exact ⟨x, (fun t ht => hXY t (hx t ht)), h1, h2⟩
    have hn : 0 ≤ smooth (tau c) D (indicatorW (coactive A i j)) := by
      apply (smooth_bound (tau_bounds c).1 (tau_bounds c).2 D _ _).1
      intro E
      unfold indicatorW
      split <;> norm_num
    rw [show badTerm A D i j = (fun X => indicatorW (coactive A i j) (gate D X)) by
      funext X; simp only [badTerm, ite_eq_left h]]
    refine (increasing_bias (5000*(c+1)) (by omega) (tau c)
      (tau_bounds c).1 (tau_bounds c).2 (bias_power c) _ hmono D).trans ?_
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (95/100:ℝ)^250 :=
        (pow_le_pow_left₀ hn h.le _).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      _ ≤ (1/10000:ℝ) := by norm_num
  · rw [show badTerm A D i j = (fun _ => 0) by funext X; simp [badTerm,h], avg_const]
    positivity

private def badSum (A : W n → Fin (2^c) → Bool) (D X : W n) : ℝ :=
  ∑ i, ∑ j, badTerm A D i j X

private lemma badSum_nonneg (A : W n → Fin (2^c) → Bool) (D X : W n) :
    0 ≤ badSum A D X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => bad_nonneg A D i j X

private lemma badSum_lb (A : W n → Fin (2^c) → Bool) (D X : W n)
    (i j : Fin (2^c)) (hi : A (gate D X) i = true) (hj : A (gate D X) j = true)
    (h : smooth (tau c) D (indicatorW (coactive A i j)) < 95/100) :
    1 ≤ badSum A D X := by
  have he : coactive A i j (gate D X) := ⟨gate D X, fun _ h => h, hi, hj⟩
  have hb : badTerm A D i j X = 1 := by simp [badTerm, h, indicatorW, he]
  calc
    (1:ℝ) = _ := hb.symm
    _ ≤ ∑ l, badTerm A D i l X :=
      single_le_sum (f:=fun l => badTerm A D i l X)
        (fun l _ => bad_nonneg A D i l X) (mem_univ _)
    _ ≤ badSum A D X :=
      single_le_sum (f:=fun k => ∑ l, badTerm A D k l X)
        (fun k _ => Finset.sum_nonneg fun l _ => bad_nonneg A D k l X) (mem_univ _)

private lemma badSum_avg (A : W n → Fin (2^c) → Bool) (D : W n) :
    avg (badSum A D) ≤ 1/10000 := by
  unfold badSum
  simp only [avg_sum]
  calc
    _ ≤ ∑ _i : Fin (2^c), ∑ _j : Fin (2^c), (1/10000:ℝ)^(c+1) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => bad_avg A D i j
    _ = (2 * 2 * (1/10000:ℝ))^c * (1/10000) := by
      simp [pow_succ, mul_pow]
      ring
    _ ≤ 1 / 10000 := mul_le_of_le_one_left (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num))

lemma reliability (C : Cover n c) (D : W n) :
    avg (fun X => avg (fun Y => if good C D (gate D X) (gate (rev D) Y)
      then (0 : ℝ) else 1)) ≤ 1/1000 := by
  have hp (X Y : W n) :
      (if good C D (gate D X) (gate (rev D) Y) then (0 : ℝ) else 1)
        ≤ badSum C.A D X + badSum C.B (rev D) Y := by
    have hX := badSum_nonneg C.A D X
    have hY := badSum_nonneg C.B (rev D) Y
    split
    · exact add_nonneg hX hY
    · rename_i h
      by_contra! hh
      apply h
      constructor
      · intro i j hij hi hj
        by_contra! hlt
        have he : graph C i j = indicatorW (coactive C.A i j) := by
          funext E
          simp [graph,hij,indicatorW]
        rw [he] at hlt
        linarith [badSum_lb C.A D X i j hi hj hlt]
      · intro i j hij hi hj
        by_contra! hlt
        have hlt' : smooth (tau c) (rev D) (indicatorW (coactive C.B i j)) < 95/100 := by
          linarith [bob_transfer C D i j hij]
        linarith [badSum_lb C.B (rev D) Y i j hi hj hlt']
  refine (avg_mono fun X => avg_mono fun Y => hp X Y).trans ?_
  simp only [avg_add, avg_const]
  linarith [badSum_avg C.A D, badSum_avg C.B (rev D)]

end UAM
