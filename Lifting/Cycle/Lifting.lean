module
public import Lifting.Cycle.Recovery
public import Lifting.Cycle.Protocol

/-! # From recovery to tiling rank and deterministic communication -/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open Finset FourBit.Algebra Cslib.Communication Cslib.Communication.Lifting

variable {X Y K N A J : Type*} [Field K] [Fintype X] [Fintype Y] [Fintype N]
  [DecidableEq N] [Fintype A] [Fintype J] {g : X → Y → Bool} {b : ℝ}

theorem hard_iff {R : Cube N → A → Prop} {d : ℕ} :
    hard K R d ↔ ¬ ∃ e : A → Finset N → K, (∀ i S, d ≤ S.card → e i S = 0) ∧
      (∀ z i, ¬ R z i → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  constructor
  · rintro h ⟨e,hc,hv,hn⟩
    obtain ⟨i,hi⟩ := h (fun i => evalMultilinear (e i)) hn (fun i z => hv z i)
    exact hi (below_eval _ (hc i))
  · intro h
    exact hard_relabel h (id : A → A)

omit [Fintype A] in
/-- Support and normalization survive recovery without any restriction on the
entries of the tiling or on the number of occurrences of a label. -/
theorem partition {R : Cube N → A → Prop} (label : J → A)
    (M : J → Matrix (N → X) (N → Y) K)
    (norm : ∀ x y, ∑ j, M j x y = 1)
    (valid : ∀ j x y, M j x y ≠ 0 → R (word g x y) (label j))
    {a : (N → X) → K} {c : (N → Y) → K}
    (hn : ∀ z, profile g a c (fun _ _ => 1) z = 1) :
    (∀ z, ∑ j, profile g a c (M j) z = 1) ∧
    (∀ j z, ¬ R z (label j) → profile g a c (M j) z = 0) := by
  constructor
  · intro z
    rw [← profile_sum g a c (fun j x y => M j x y)]
    simp_rw [norm]
    exact hn z
  · intro j z hz
    unfold profile
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    by_cases he : word g x y = z
    · have h : M j x y = 0 := by
        by_contra hne
        exact hz (he ▸ valid j x y hne)
      simp [h]
    · simp [he]

theorem rank_sum {R : Cube N → A → Prop} {d : ℕ} (hd : hard K R d) (label : J → A)
    (M : J → Matrix (N → X) (N → Y) K)
    (norm : ∀ x y, ∑ j, M j x y = 1)
    (valid : ∀ j x y, M j x y ≠ 0 → R (word g x y) (label j))
    (recov : Recovered g b (fun _ => 1) M) :
    b ^ d ≤ ∑ j, ((M j).rank : ℝ) := by
  obtain ⟨a,c,hn,hb⟩ := recov
  obtain ⟨hp,hv⟩ := partition label M norm valid hn
  obtain ⟨i,hi⟩ := hard_relabel (hard_iff.mp hd) label
    (fun j => profile g a c (M j)) hp hv
  simpa using hb i d hi

/-- Independent degree thresholds for the different answers. -/
theorem priced {R : Cube N → A → Prop} (hb : 0 < b) (d : A → ℕ)
    (hd : ∀ P : A → Cube N → K, (∀ z, ∑ j, P j z = 1) →
      (∀ j z, ¬ R z j → P j z = 0) → ∃ j, ¬ below (d j) (P j))
    (M : A → Matrix (N → X) (N → Y) K)
    (norm : ∀ x y, ∑ j, M j x y = 1)
    (valid : ∀ j x y, M j x y ≠ 0 → R (word g x y) j)
    (recov : Recovered g b (fun j => (b ^ d j)⁻¹) M) :
    1 ≤ ∑ j, (b ^ d j)⁻¹ * ((M j).rank : ℝ) := by
  obtain ⟨a,c,hn,hbound⟩ := recov
  obtain ⟨hp,hv⟩ := partition (R := R) id M norm valid hn
  obtain ⟨i,hi⟩ := hd (fun j => profile g a c (M j)) hp hv
  simpa only [inv_mul_cancel₀ (pow_ne_zero (d i) hb.ne')] using hbound i (d i) hi

section Constants
/-- Universal properties use small finite index sets, in particular every
Fin n. The underlying bounds above allow index sets in any universe. -/
def Weighted (g : X → Y → Bool) (K : Type*) [Field K] (b : ℝ) : Prop :=
  ∀ {N J : Type} [Fintype N] [DecidableEq N] [Fintype J] (w : J → ℝ), (∀ j, 0 < w j) →
    ∀ M : J → Matrix (N → X) (N → Y) K, Recovered g b w M

def TilingBound (g : X → Y → Bool) (K : Type*) [Field K] (b : ℝ) : Prop :=
  ∀ {N A J : Type} [Fintype N] [DecidableEq N] [Fintype A] [Fintype J]
    (R : Cube N → A → Prop), (∀ z, ∃ a, R z a) →
    ∀ d, hard K R d → ∀ (label : J → A) (M : J → Matrix (N → X) (N → Y) K),
      (∀ x y, ∑ j, M j x y = 1) →
      (∀ j x y, M j x y ≠ 0 → R (word g x y) (label j)) →
      b ^ d ≤ ∑ j, ((M j).rank : ℝ)

def CommBound (g : X → Y → Bool) (K : Type*) [Field K] (c : ℝ) : Prop :=
  ∀ {N A : Type} [Fintype N] [DecidableEq N] [Fintype A]
    (R : Cube N → A → Prop), (∀ z, ∃ a, R z a) →
    ∀ d, hard K R d → ∀ p : Protocol (N → X) (N → Y) A,
      (∀ x y, R (word g x y) (p.run x y)) → c * d ≤ (p.depth : ℝ)

def Exponential (g : X → Y → Bool) (K : Type*) [Field K] : Prop :=
  ∃ b : ℝ, 1 < b ∧ TilingBound g K b

def LinearCommunication (g : X → Y → Bool) (K : Type*) [Field K] : Prop :=
  ∃ c : ℝ, 0 < c ∧ CommBound g K c

theorem Weighted.tiling (h : Weighted g K b) : TilingBound g K b := by
  intro N A J _ _ _ _ R _ d hd label M hn hv
  exact rank_sum hd label M hn hv (h _ (fun _ => zero_lt_one) M)

theorem TilingBound.communication (h : TilingBound g K b) (hb : 1 < b)
    {m : ℕ} (hm : 2 < b ^ m) : CommBound g K (1 / m) := by
  intro N A _ _ _ R total d hd p hp
  obtain ⟨label,T,hn,hv,hr⟩ := protocol_tiles K p
  have hbd : b ^ d ≤ (2 : ℝ) ^ p.depth := by
    refine (h R total d hd label T hn ?_).trans ?_
    · intro j x y hne
      rw [hv j x y hne]
      exact hp x y
    · exact_mod_cast hr
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at hm)
  have hle : d ≤ m * p.depth := by
    by_contra! hlt
    apply hbd.not_gt
    calc
      (2 : ℝ) ^ p.depth ≤ (b ^ m) ^ p.depth := pow_le_pow_left₀ (by norm_num) hm.le _
      _ = b ^ (m * p.depth) := (pow_mul _ _ _).symm
      _ < b ^ d := pow_lt_pow_right₀ hb hlt
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : 0 < (m:ℝ)), mul_comm]
  exact_mod_cast hle

theorem Exponential.communication (h : Exponential g K) : LinearCommunication g K := by
  obtain ⟨b,hb,t⟩ := h
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt 2 hb
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at hm)
  exact ⟨1 / m, by positivity, t.communication hb hm⟩
end Constants

end AlgebraicCycle
