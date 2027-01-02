module

public import Lifting.PHCC.Growth
public import Lifting.PHCC.Recovery
public import Lifting.PHCC.Simulation

@[expose] public section

/-!
# From rectangle circuits to periods
For fixed p and a concrete depth d, take the square of a polylogarithm
as the window scale. The chosen error covers the entire window in one union
bound. All parameter choices are independent of the profile.
-/
namespace PHCC
open Filter

/-- One unit of slack for each shift in a length-(m+1) window. -/
def budget (p d b : ℕ) := (b+(b+32)+d+p+2)^(10*(d+1))
def scale (p d b : ℕ) := (b + budget p d b + 8)^2

theorem finite_lower {X Y : Type} {g : X → Y → Bool} (hg : DependsOnBoth g)
    {s p n d b m a : ℕ} {F : ℕ → Bool} (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (hc : RC p (2^b) d (Lift g F n))
    (hm : m = scale p d b) (hw : m+1 ≤ 2^b) (ha : m+1 ≤ p^a) :
    Central F n (5*m) (s*p^a) := by
  classical
  by_cases hsize : 2*m ≤ n
  · obtain ⟨K,hK,halg,hchar,hprice⟩ := geo
    let _ : Field K := hK
    let _ : IsAlgClosed K := halg
    let _ : CharP K p := hchar
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨e,he⟩ := padded_circuits (m:=m) hg hs hx hc
    apply undo_orient (e:=e)
    have hlarge : 64 ≤ m := by
      rw [hm,scale]
      exact Nat.pow_le_pow_left (show 8 ≤ b + budget p d b + 8 by omega) 2
    apply period_of_approximants (K:=K) (B:=budget p d b) (p:=p)
      _ (hprice m hlarge) hm hlarge hw (by omega) hs ha
    intro j hj hj'
    exact sim (K:=K) p b d (b+32) (Prod.fst : Bits m × Bits m → Bits m)
      Prod.snd (he j (by omega) (by omega))
  · intro j h₁ h₂; omega

/-- The functions are indexed by the number of uses of a fixed gadget.
As usual a finite initial segment of lengths does not matter. -/
def QRect {X Y : Type} (p : ℕ) (g : X → Y → Bool) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧ ∀ᶠ n in atTop, RC p (2^(b n)) d (Lift g (F n) n)

def PolyRect {X Y : Type} (p : ℕ) (g : X → Y → Bool) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ d C : ℕ, ∀ᶠ n in atTop, RC p ((n+2)^C) d (Lift g (F n) n)

def ShortPeriod (F : ℕ → ℕ → Bool) (s : ℕ) : Prop :=
  ∃ u : ℕ → ℕ, PL u ∧ ∀ᶠ n in atTop, Central (F n) n (u n) s

def PrimePeriod (F : ℕ → ℕ → Bool) (s p : ℕ) : Prop :=
  ∃ u a : ℕ → ℕ, PL u ∧ PL (fun n => p^(a n)) ∧
    ∀ᶠ n in atTop, Central (F n) n (u n) (s*p^(a n))

variable {X Y : Type} {g : X → Y → Bool} {F : ℕ → ℕ → Bool} {s p : ℕ}

theorem poly_to_q (h : PolyRect p g F) : QRect p g F := by
  obtain ⟨d,C,hc⟩ := h
  obtain ⟨b,hb,hw⟩ := (PL.const C).exponential 0
  refine ⟨d,b,hb,?_⟩
  filter_upwards [hc,hw] with n hd hn
  exact hd.widen hn

theorem mod_necessary (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (h : QRect p g F) : PrimePeriod F s p := by
  obtain ⟨d,B,hB,hc⟩ := h
  let b := fun n => B n + (Nat.log 2 n + 2)
  have hb : PL b := hB.add PL.base
  let m := fun n => scale p d (b n)
  have hbud : PL (fun n => budget p d (b n)) :=
    ((((hb.add (hb.add (PL.const 32))).add (PL.const d)).add
      (PL.const p)).add (PL.const 2)).pow _
  have hm : PL m := ((hb.add hbud).add (PL.const 8)).pow 2
  choose a ha using fun n => prime_cover p (m n) hp
  have hq : PL (fun n => p^(a n)) :=
    ((PL.const p).mul (hm.add (PL.const 1))).mono (Eventually.of_forall fun n => (ha n).2)
  refine ⟨_,a,(PL.const 5).mul hm,hq,?_⟩
  filter_upwards [hm.small,hc] with n hn hcir
  have hw : m n + 1 ≤ 2^(b n) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    refine le_trans (by omega : m n + 1 ≤ 2^(Nat.log 2 n).succ)
      (Nat.pow_le_pow_right (by decide) (by unfold b; omega))
  exact finite_lower hg hs hx hp geo
    (hcir.widen (Nat.pow_le_pow_right (by decide) (by unfold b; omega : B n ≤ b n)))
    rfl hw (ha n).1

theorem allow_mod (p : ℕ) (h : QRect 0 g F) : QRect p g F := by
  obtain ⟨d,b,hb,hc⟩ := h
  exact ⟨d,b,hb,hc.mono fun _ hn => hn.allow⟩

theorem intersect_periods (hs : 0 < s) (h2 : PrimePeriod F s 2)
    (h3 : PrimePeriod F s 3) : ShortPeriod F s := by
  obtain ⟨u,a,hu,ha,pa⟩ := h2
  obtain ⟨v,b,hv,hb,pb⟩ := h3
  have size := (((hu.add hv).add ((PL.const s).mul (ha.add hb))).add (hu.add hv)).small
  refine ⟨_,hu.add hv,?_⟩
  filter_upwards [pa,pb,size] with n hα hβ hsize
  intro j hj hj'
  have hcop : (2^a n).Coprime (3^b n) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  apply coprime_periods (F n) (u n + v n) (n-(u n+v n)) s (2^a n) (3^b n)
    hs (by positivity) (by positivity) hcop (by omega) _ _ j hj (by omega)
  · intros; apply hα <;> omega
  · intros; apply hβ <;> omega

theorem ph_necessary (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (geo2 : Geometry 2) (geo3 : Geometry 3)
    (h : QRect 0 g F) : ShortPeriod F s :=
  intersect_periods (by omega)
    (mod_necessary hg hs hx Nat.prime_two geo2 (allow_mod 2 h))
    (mod_necessary hg hs hx Nat.prime_three geo3 (allow_mod 3 h))

end PHCC

/-!
# Interleaving the residue classes of a symmetric profile

A part is indexed by the ambient input length n, but has its own number
of bits. Thus the two parity classes can have different lengths.
-/

namespace PHCC

open Filter

/-- The profile in residue class r modulo s, indexed by ambient length n. -/
def partProfile (F : ℕ → ℕ → Bool) (s r : ℕ) (n w : ℕ) := F n (r+s*w)

/-- Last weight index in the residue class, for n ≥ r. -/
def partLength (s r n : ℕ) := (n-r)/s

/-- The prime-power period condition for profiles of varying lengths N(n). -/
def AtPeriod (N : ℕ → ℕ) (F : ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  ∃ u a : ℕ → ℕ, PL u ∧ PL (fun n => p^(a n)) ∧
    ∀ᶠ n in atTop, Central (F n) (N n) (u n) (p^(a n))

/-- Every multiple of a central period works on the same interval. -/
private theorem central_multiple {F : ℕ → Bool} {n u q Q : ℕ}
    (hc : Central F n u q) (hd : q ∣ Q) : Central F n u Q := by
  obtain ⟨k, rfl⟩ := hd
  intro j hj hj'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hj' ⊢
    exact (ih (by omega)).trans (hc _ (by omega) hj')

/-- A common period for even and odd weights gives twice that period
for the original word. The division by two rounds down in each part. -/
private theorem join_parity {F : ℕ → ℕ → Bool} {n u v q : ℕ}
    (he : Central (partProfile F 2 0 n) (partLength 2 0 n) u q)
    (ho : Central (partProfile F 2 1 n) (partLength 2 1 n) v q) :
    Central (F n) n (2*(u+v)) (2*q) := by
  intro j hj hj'
  unfold partLength at he ho
  by_cases h : j % 2 = 0
  · have e := he (j/2) (by omega) (by omega)
    unfold partProfile at e
    rwa [show 0 + 2*(j/2) = j by omega, show 0 + 2*(j/2+q) = j + 2*q by omega] at e
  · have o := ho (j/2) (by omega) (by omega)
    unfold partProfile at o
    rwa [show 1 + 2*(j/2) = j by omega, show 1 + 2*(j/2+q) = j + 2*q by omega] at o

/-- A central period s times a polylogarithmic power of p is equivalent
to a polylogarithmic p-power period in each residue class modulo s. -/
theorem interleave {s p : ℕ} (hs : s = 1 ∨ s = 2) (hp : p.Prime)
    (F : ℕ → ℕ → Bool) :
    PrimePeriod F s p ↔ ∀ r < s, AtPeriod (partLength s r) (partProfile F s r) p := by
  constructor
  · rintro ⟨u, a, hu, ha, h⟩ r _
    refine ⟨u, a, hu, ha, ?_⟩
    filter_upwards [h, eventually_ge_atTop r] with n hn hr
    intro j hj hj'
    unfold partLength at hj'
    unfold partProfile
    rw [Nat.mul_add, ← Nat.add_assoc]
    apply hn <;> rcases hs with rfl | rfl <;> omega
  · intro h
    rcases hs with rfl | rfl
    · have hF : partProfile F 1 0 = F := by funext n w; simp [partProfile]
      simpa [AtPeriod, PrimePeriod, hF, partLength] using h 0 (by decide)
    obtain ⟨u, a, hu, ha, he⟩ := h 0 (by decide)
    obtain ⟨v, b, hv, hb, ho⟩ := h 1 (by decide)
    let A (n : ℕ) := max (a n) (b n)
    have hA : PL (fun n => p^(A n)) := by
      apply (ha.mul hb).mono
      apply Eventually.of_forall
      intro n
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right hp.pos (max_le (by omega) (by omega))
    refine ⟨_, A, (PL.const 2).mul (hu.add hv), hA, ?_⟩
    filter_upwards [he, ho] with n he' ho'
    exact join_parity
      (central_multiple he' (Nat.pow_dvd_pow p (le_max_left _ _)))
      (central_multiple ho' (Nat.pow_dvd_pow p (le_max_right _ _)))

end PHCC
