module

public import Lifting.PHCC.Blocks
public import Lifting.PHCC.Lower

@[expose] public section

/-!
# Recovering the minimal prime-power residue from a polynomial-size lift

An equality of two strings of shifted answers forces their displacement to be
a period. Taking the gcd with the original period shows that the two overlap
counts are congruent modulo the minimal prime power. The shifted tests run
in parallel, so the reduction preserves polynomial size at fixed depth.
-/

namespace PHCC
open Filter

namespace PolyNecessary

variable {n u p s a m P W d : ℕ} {F : ℕ → Bool}

private theorem oriented (e : Bool) (hc : Central F n u P) :
    Central (orient F n e) n u P := by
  cases e with
  | false => exact hc
  | true =>
    intro j hj hj'
    have h := hc (n-(j+P)) (by omega) (by omega)
    simp only [orient, ite_true, show n - (j+P) + P = n - j by omega] at h ⊢
    exact h.symm

private theorem eq_center (hc : Central F n u P) {i j : ℕ}
    (hi : u ≤ i) (hi' : i + u ≤ n) (hj : u ≤ j) (hj' : j + u ≤ n)
    (he : i ≡ j [MOD P]) : F i = F j := by
  have aux (w z : ℕ) (hw : u ≤ w) (hz : z + u ≤ n) (hle : w ≤ z)
      (hm : w ≡ z [MOD P]) : F w = F z := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hle).mp hm
    have heq : z = w + P * k := by omega
    rw [heq] at hz ⊢
    clear heq hk hm hle
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc] at hz ⊢
      exact (ih (by omega)).trans (hc _ (by omega) hz)
  rcases le_total i j with h | h
  · exact aux i j hi hj' h he
  · exact (aux j i hj hi' h he.symm).symm

/-- Minimality forces the multiplier of every other short period to be a
multiple of the selected prime power. -/
private theorem period_dvd (hp : p.Prime) (hs : 0 < s)
    (hc : Central F n u (s*p^a)) (hmin : ∀ b, Central F n u (s*p^b) → a ≤ b)
    {r : ℕ} (hr : Central F n u (s*r))
    (hlen : u + s*p^a + s*r + u ≤ n) : p^a ∣ r := by
  by_cases hr0 : r = 0
  · simp [hr0]
  let g := Nat.gcd (p^a) r
  have hq : 0 < p^a := pow_pos hp.pos _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left r hq
  have hgq : g ∣ p^a := Nat.gcd_dvd_left _ _
  have hgr : g ∣ r := Nat.gcd_dvd_right _ _
  have ha : s*g*(p^a/g) = s*p^a := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hgq]
  have hb : s*g*(r/g) = s*r := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hgr]
  have hgc : Central F n u (s*g) := by
    intro j hj hj'
    apply coprime_periods F u (n-u) (s*g) (p^a/g) (r/g) (Nat.mul_pos hs hg)
      (Nat.div_pos (Nat.le_of_dvd hq hgq) hg)
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hgr) hg)
      (Nat.coprime_div_gcd_div_gcd hg) _ _ _ j hj (by omega)
    · rw [Nat.mul_add, ha, hb]; omega
    · rw [ha]; intro k hk hk'; exact hc k hk (by omega)
    · rw [hb]; intro k hk hk'; exact hr k hk (by omega)
  obtain ⟨b, hba, hgb⟩ := (Nat.dvd_prime_pow hp).mp hgq
  rw [hgb] at hgc hgr
  have he := Nat.le_antisymm (hmin b hgc) hba
  exact he.symm ▸ hgr

/-- Pick a representative of i modulo P in the interval starting at B. -/
private theorem representative (hP : 0 < P) (i B : ℕ) :
    ∃ j : ℕ, B ≤ j ∧ j < B + 2*P ∧ j ≡ i [MOD P] := by
  refine ⟨P*(B/P+1) + i%P, ?_, ?_, ?_⟩
  · rw [Nat.mul_succ]
    have := Nat.mod_add_div B P
    have := Nat.mod_lt B hP
    omega
  · rw [Nat.mul_succ]
    have := Nat.mul_div_le B P
    have := Nat.mod_lt i hP
    omega
  · simp only [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]

private theorem collision (hp : p.Prime) (hs : s = 1 ∨ s = 2)
    (hc : Central F n u (s*p^a)) (hmin : ∀ b, Central F n u (s*p^b) → a ≤ b)
    (hu : u ≤ m) (hq : 2*(s*p^a) ≤ m) (hn : 10*m ≤ n)
    {w v : ℕ} (hw : w ≤ m) (hv : v ≤ m) (hle : w ≤ v)
    (he : ∀ j : Fin (2*(s*p^a)), F (m+j.val+s*w) = F (m+j.val+s*v)) :
    w ≡ v [MOD p^a] := by
  have sw : s*w ≤ 2*m := Nat.mul_le_mul (by omega) hw
  have sv : s*v ≤ 2*m := Nat.mul_le_mul (by omega) hv
  have sd : s*(v-w) = s*v - s*w := Nat.mul_sub _ _ _
  have hs' : 0 < s := by omega
  have hP := Nat.mul_pos hs' (pow_pos hp.pos a)
  apply (Nat.modEq_iff_dvd' hle).mpr
  apply period_dvd hp hs' hc hmin _ (by omega)
  intro i hi hi'
  obtain ⟨j, hj, hj', hji⟩ := representative hP i (m+s*w)
  let z : Fin (2*(s*p^a)) := ⟨j-(m+s*w), by omega⟩
  have hz : m+z.val+s*w = j := by dsimp [z]; omega
  have hz' : m+z.val+s*v = j+s*(v-w) := by
    have := Nat.mul_le_mul_left s hle
    omega
  have hh := he z
  rw [hz, hz'] at hh
  exact (eq_center hc hi (by omega) (by omega) (by omega) hji.symm).trans
    (hh.trans (eq_center hc (by omega) (by omega) (by omega) hi'
      (hji.add_right (s*(v-w)))))

/-- An equality test on the entire shifted word is a residue test. -/
private theorem test_iff (hp : p.Prime) (hs : s = 1 ∨ s = 2)
    (hc : Central F n u (s*p^a)) (hmin : ∀ b, Central F n u (s*p^b) → a ≤ b)
    (hu : u ≤ m) (hq : 2*(s*p^a) ≤ m) (hn : 10*m ≤ n)
    {w v : ℕ} (hw : w ≤ m) (hv : v ≤ m) :
    w ≡ v [MOD p^a] ↔
      ∀ j : Fin (2*(s*p^a)), F (m+j.val+s*w) = F (m+j.val+s*v) := by
  constructor
  · intro he j
    have sw : s*w ≤ 2*m := Nat.mul_le_mul (by omega) hw
    have sv : s*v ≤ 2*m := Nat.mul_le_mul (by omega) hv
    exact eq_center hc (by omega) (by omega) (by omega) (by omega)
      ((he.mul_left' s).add_left (m+j.val))
  · intro he
    rcases le_total w v with h | h
    · exact collision hp hs hc hmin hu hq hn hw hv h he
    · exact (collision hp hs hc hmin hu hq hn hv hw h (fun j => (he j).symm)).symm

private theorem block_test {X Y : Type} {g : X → Y → Bool}
    (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime)
    (hc : Central F n u (s*p^a)) (hmin : ∀ b, Central F n u (s*p^b) → a ≤ b)
    (hu : u ≤ m) (hq : 2*(s*p^a) ≤ m) (hn : 10*m ≤ n) (hw : m ≤ W)
    (h : RC p W d (Lift g F n)) (r : ℕ) :
    RC p W (d+2) (fun x y : Bits m => decide (bitOverlap x y % p^a = r % p^a)) := by
  obtain ⟨e,he⟩ := padded_circuits (m := m) hg hs hx h
  let G := orient F n e
  let t := r % p^a
  have ht : t ≤ m := by
    have h1 := Nat.mod_lt r (pow_pos hp.pos a)
    have h2 : p^a ≤ s*p^a := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.le.trans (h2.trans (by omega))
  have hm : ∀ b, Central G n u (s*p^b) → a ≤ b :=
    fun b hb => hmin b (undo_orient hb)
  have hc' := oriented e hc
  have hw' : Fintype.card (Fin (2*(s*p^a))) ≤ W := by rw [Fintype.card_fin]; omega
  have H := RC.conj hw'
    (fun j (x y : Bits m) =>
      decide (G (m+j.val+s*bitOverlap x y) = G (m+j.val+s*t)))
    (fun j => Upper.test (he (m+j.val) (by omega) (by omega)) _)
  convert H using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have htst := test_iff hp hs hc' hm hu hq hn (overlap_le x y) ht
  simpa only [Nat.ModEq, t, Nat.mod_mod, G] using htst

private theorem minimize (F : ℕ → Bool) (n u s p b : ℕ) :
    ∃ a ≤ b, Central F n u (s*p^b) →
      Central F n u (s*p^a) ∧ ∀ c, Central F n u (s*p^c) → a ≤ c := by
  classical
  by_cases h : Central F n u (s*p^b)
  · have he : ∃ c, Central F n u (s*p^c) := ⟨b,h⟩
    exact ⟨Nat.find he, Nat.find_min' he h, fun _ =>
      ⟨Nat.find_spec he, fun _ => Nat.find_min' he⟩⟩
  · exact ⟨b, le_rfl, fun hb => (h hb).elim⟩

end PolyNecessary

variable {X Y : Type} {g : X → Y → Bool} {F : ℕ → ℕ → Bool} {s p : ℕ}

/-- For any supplied polylogarithmic trim and period, take the least
working prime power for that same trim. This part needs no geometric input. -/
theorem poly_mod_at_trim (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime)
    (h : PolyRect p g F) {u b : ℕ → ℕ} (hu : PL u) (hb : PL (fun n => p^(b n)))
    (hper : ∀ᶠ n in atTop, Central (F n) n (u n) (s*p^(b n))) :
    ∃ a : ℕ → ℕ, PL (fun n => p^(a n)) ∧
      (∀ᶠ n in atTop, Central (F n) n (u n) (s*p^(a n)) ∧
        ∀ c, Central (F n) n (u n) (s*p^c) → a n ≤ c) ∧
      PolyZ p (fun n => p^(a n)) := by
  choose a ha using fun n => PolyNecessary.minimize (F n) n (u n) s p (b n)
  have hq : PL (fun n => p^(a n)) :=
    hb.mono (Eventually.of_forall fun n => Nat.pow_le_pow_right hp.pos (ha n).1)
  have hmin := hper.mono fun n he => (ha n).2 he
  obtain ⟨d,C,hcir⟩ := h
  refine ⟨a, hq, hmin, d+2+4, C+20, ?_⟩
  have hsize := ((PL.const 10).mul ((PL.const 2).mul ((PL.const s).mul hq))).small
  filter_upwards [hmin, hcir, ((PL.const 10).mul hu).small, hsize, hq.small,
    eventually_ge_atTop (20 : ℕ)] with n hc hd hu' hs' hq' hn
  let W := (n+2)^(C+20)
  have hW : n+2 ≤ W := Nat.le_self_pow (by omega : C+20 ≠ 0) _
  have hw : (p^(a n))^20 ≤ W :=
    (Nat.pow_le_pow_left (by omega : p^(a n) ≤ n+2) 20).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 20 ≤ C+20))
  have hd' : RC p W d (Lift g (F n) n) :=
    hd.widen (Nat.pow_le_pow_right (by omega) (by omega : C ≤ C+20))
  have ht := PolyNecessary.block_test (m := n/10) hg hs hx hp hc.1 hc.2
    (by omega) (by omega) (by omega) (by omega) hd'
  have H := expand_blocks (n := n) (pow_pos hp.pos (a n)) (by omega)
    (by omega : 20 ≤ W) hw ht 0
  convert H using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [ZPred, decide_eq_true_eq]
  rw [Nat.zero_mod]

/-- Necessity in the polynomial-size normal form with the smallest
prime-power modulus for the chosen trim. -/
theorem poly_mod_necessary_minimal (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (h : PolyRect p g F) :
    ∃ u a : ℕ → ℕ, PL u ∧ PL (fun n => p^(a n)) ∧
      (∀ᶠ n in atTop, Central (F n) n (u n) (s*p^(a n)) ∧
        ∀ c, Central (F n) n (u n) (s*p^c) → a n ≤ c) ∧
      PolyZ p (fun n => p^(a n)) := by
  obtain ⟨u,b,hu,hb,hper⟩ := mod_necessary hg hs hx hp geo (poly_to_q h)
  obtain ⟨a,ha,hmin,hz⟩ := poly_mod_at_trim hg hs hx hp h hu hb hper
  exact ⟨u,a,hu,ha,hmin,hz⟩

theorem poly_mod_necessary (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (h : PolyRect p g F) : PolyNormal F s p := by
  obtain ⟨u,a,hu,ha,hmin,hz⟩ := poly_mod_necessary_minimal hg hs hx hp geo h
  exact ⟨u,a,hu,ha,hmin.mono fun _ hn => hn.1,hz⟩

end PHCC
