import PCProof.TseitinPC
import PCProof.CircuitBound
import PCProof.WalshCut
import PCProof.Lifting
import PCProof.PotentialExpander

/-!
# The explicit Walsh graph as a monotone span function

The graph has one arc per vertex and move. Loops correspond to unused
variables, and the vertex of charge 1 is the origin. Nothing in the graph,
its charge or the labels of its generators depends on a choice of expander.
-/

namespace PCL.Walsh
open Finset SpanGame

variable {n : ℕ}

abbrev Arc (n : ℕ) := Act × V n

def incident (n : ℕ) (v : V n) : Finset (Arc n) :=
  univ.filter fun p => p.2 ≠ move p.1 p.2 ∧ (p.2 = v ∨ move p.1 p.2 = v)

def charge (n : ℕ) (v : V n) : Bit := if v = 0 then 1 else 0

lemma charged (n : ℕ) : ∑ v, charge n v = 1 := by simp [charge]

lemma arc_count (n : ℕ) : Fintype.card (Arc n) = 8 * Fintype.card (V n) := by
  rw [Fintype.card_prod]
  congr 1

lemma vertex_count (n : ℕ) : Fintype.card (V n) = 4^n := by
  simp [V,W,Bit,ZMod.card,← mul_pow]

lemma degree (n : ℕ) (v : V n) : (incident n v).card ≤ 16 := by
  let outgoing : Finset (Arc n) := univ.image (fun a : Act => (a,v))
  let incoming : Finset (Arc n) := univ.image (fun a : Act => (a,move a v))
  have hc : (univ : Finset Act).card = 8 := by simp [Act]
  have ho : outgoing.card ≤ 8 := card_image_le.trans hc.le
  have hi : incoming.card ≤ 8 := card_image_le.trans hc.le
  have sub : incident n v ⊆ outgoing ∪ incoming := by
    rintro ⟨a,w⟩ h
    rcases (mem_filter.mp h).2.2 with h' | h'
    · change w = v at h'
      subst w
      exact mem_union_left _ (mem_image.mpr ⟨a,mem_univ _, rfl⟩)
    · change move a w = v at h'
      subst v
      exact mem_union_right _ (mem_image.mpr ⟨a,mem_univ _, by simp [move_invol]⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

lemma sum_incident (S : Finset (V n)) (p : Arc n) :
    (∑ v ∈ S, if p ∈ incident n v then (1 : Bit) else 0) =
    (if p.2 ∈ S then 1 else 0) + (if move p.1 p.2 ∈ S then 1 else 0) := by
  have hsplit : ∀ v, (if p ∈ incident n v then (1 : Bit) else 0) =
      (if p.2 = v then 1 else 0) + (if move p.1 p.2 = v then 1 else 0) := by
    intro v
    by_cases h : p.2 = move p.1 p.2
    · have hn : p ∉ incident n v := fun hp => (mem_filter.mp hp).2.1 h
      rw [if_neg hn,← h,add_self]
    by_cases he : p.2 = v
    · subst v
      simp [incident, h, Ne.symm h]
    · simp [incident, h, he]
  simp only [hsplit, sum_add_distrib, sum_ite_eq]

lemma even (n : ℕ) (p : Arc n) :
    (∑ v, if p ∈ incident n v then (1 : Bit) else 0) = 0 := by
  rw [sum_incident]
  simp [add_self]

lemma boundary (S : Finset (V n)) :
    cut (incident n) S = (univ.filter (fun p : Arc n =>
      ¬ (p.2 ∈ S ↔ move p.1 p.2 ∈ S))) := by
  ext p
  simp only [cut, mem_filter, mem_univ, true_and, sum_incident]
  by_cases hx : p.2 ∈ S <;> by_cases hy : move p.1 p.2 ∈ S <;> simp [hx,hy,add_self]

def Gap (n : ℕ) : Prop :=
    ∀ f : V n → ℚ, (∑ w : V n, if w = 0 then 0 else walsh f w ^ 2) ≤
       6 * ∑ a : Act, ∑ w : V n, (walsh (fun x => f x - f (move a x)) w)^2

lemma medium_cut (hg : Gap n) :
    ShoreGap (incident n) (Fintype.card (Arc n) / 512) := by
  intro S hhi hc
  by_contra! hlo
  have h := expansion n hg S hlo hhi
  have hx : Fintype.card (V n) ≤ 54 * (cut (incident n) S).card := by rw [boundary]; exact h
  rw [arc_count] at hc
  have hv : 0 < Fintype.card (V n) := Fintype.card_pos
  omega

/-- Invariance under every move makes the indicator of S a constant,
by vanishing of its nonzero Fourier modes. -/
lemma connected (hg : Gap n) (S : Finset (V n)) (he : cut (incident n) S = ∅) :
    S = ∅ ∨ S = univ := by
  rw [boundary] at he
  have inv (a : Act) (x : V n) : x ∈ S ↔ move a x ∈ S := by
    by_contra hm
    exact (notMem_empty (a,x)) (he ▸ (show (a,x) ∈
      univ.filter (fun p : Arc n => ¬(p.2 ∈ S ↔ move p.1 p.2 ∈ S)) from
         mem_filter.mpr ⟨mem_univ _,hm⟩))
  let f : V n → ℚ := fun x => if x ∈ S then 1 else 0
  have hd (a : Act) (x : V n) : f x - f (move a x) = 0 := by
    simp only [f, inv a x, sub_self]
  have hw : walsh f 0 = S.card := by simp [walsh,pair,dot,TS.sign,f]
  have hf : ∑ x, f x^2 = (S.card : ℚ) := by simp [f, ite_pow]
  have hsub : ∀ w : V n, (if w = 0 then 0 else walsh f w ^ 2) =
      walsh f w ^ 2 - (if w = 0 then walsh f 0 ^ 2 else 0) := by
    intro w
    by_cases h : w = 0 <;> simp [h]
  have hh := hg f
  simp_rw [hsub,hd] at hh
  rw [sum_sub_distrib,parseval,hf,hw] at hh
  simp [walsh] at hh
  by_cases hz : S.card = 0
  · exact Or.inl (card_eq_zero.mp hz)
  right
  apply S.eq_univ_of_card
  have hpos : (0:ℚ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hrev : (Fintype.card (V n) : ℚ) ≤ S.card := by
    apply le_of_mul_le_mul_right _ hpos
    simp [V,W,Bit,ZMod.card]
    linarith
  exact le_antisymm (card_le_univ S) (by exact_mod_cast hrev)

lemma PC_lower (hg : Gap n) (hn : 4 ≤ Fintype.card (V n)) :
    ¬Refutes ℚ (Tseitin (incident n) (charge n)) (Fintype.card (Arc n) / 512) :=
  tseitin_lower_connected (incident n) (charge n) hn (medium_cut hg) (connected hg)

def Predicate (n q : ℕ) (z : Port (incident n) (Fin q) → Prop) : Prop :=
  accepts (incident n) (charge n) z

lemma monotonicity (n q : ℕ) : Monotone (Predicate n q) :=
  monotone (incident n) (charge n)

/-- Ordinary polynomial calculus over the rationals needs linear degree. -/
theorem degree_lower (hn : 4 ≤ 4^n) :
    ¬ PolynomialCalculus ℚ (Tseitin (incident n) (charge n))
      (Fintype.card (Arc n) / 1536) 1 := by
  rw [← vertex_count] at hn
  refine tseitin_pc_connected _ _ hn ?_ (connected (gap_bound n))
  intro S hS hc
  exact medium_cut (gap_bound n) S hS (by omega)

/-- Apply the syntactic PC lifting theorem to the explicit graphs. -/
theorem dag_exponential :
    ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, 384 ≤ 4^n →
      ∀ s : ℕ, IndexDAG (Arc n) (V n) (Fin q) (Tseitin (incident n) (charge n)) s →
        2^Fintype.card (Arc n) < s := by
  obtain ⟨q,hq,lift⟩ := rectangle_lower 1536 (by decide)
  refine ⟨q,hq,?_⟩
  intro n hn
  exact lift (Arc n) (V n) ℚ _ (by rw [arc_count,vertex_count]; omega)
    (degree_lower (by omega))

private lemma room {t k L s : ℕ} (ht : 384 + k ≤ t)
    (hL : L ≤ t*k) (hs : s ≤ 2^t) : L+s ≤ 2^(8*t) := by
  have hp : t < 2^t := Nat.lt_two_pow_self
  calc
    _ ≤ 2^(t+t) + 2^(t+t) := by
      apply Nat.add_le_add
      · rw [pow_add]
        exact hL.trans (Nat.mul_le_mul hp.le (by omega))
      · exact hs.trans (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2^(t+t+1) := by rw [pow_succ, Nat.mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma port_count (n q : ℕ) [NeZero q] :
    Fintype.card (Port (incident n) (Fin q)) ≤ 4^n * q^16 := by
  simpa only [vertex_count, Fintype.card_fin] using
    length_bound (Q := Fin q) (incident n) (degree n)

/-- On the natural coordinate set no enumeration or padding is needed.
For fixed q, there are at most q^16 times as many inputs as vertices. -/
theorem native_exponential :
    ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, 384 + q^16 ≤ 4^n →
      Fintype.card (Port (incident n) (Fin q)) ≤ 4^n * q^16 ∧
      Monotone (Predicate n q) ∧
      ∀ (s : ℕ) (C : MonoCircuit (Port (incident n) (Fin q)) s),
        C.Computes (Predicate n q) → 2^(4^n) < s := by
  obtain ⟨q,hq,hard⟩ := dag_exponential
  letI : NeZero q := ⟨hq.ne'⟩
  refine ⟨q,hq,?_⟩
  intro n hn
  refine ⟨port_count n q,monotonicity n q,?_⟩
  intro s C hc
  by_contra! hs
  have h := hard n (by omega) _ (asDag _ _ (even n) (charged n) C hc)
  rw [arc_count,vertex_count] at h
  exact h.not_ge (room hn (port_count n q) hs)

/-- The largest graph order whose worst-case port budget fits in L bits. -/
def level (q L : ℕ) := Nat.log 4 (L / q^16)

private lemma fit {u L : ℕ} (hu : 0 < u) (hL : (384 + 4*u) * (4*u) ≤ L) :
    let t := 4^Nat.log 4 (L/u)
    t*u ≤ L ∧ L < t*(4*u) ∧ 384 + 4*u ≤ t ∧ L/(4*u) < t := by
  let t := 4^Nat.log 4 (L/u)
  have hu' : 0 < 4*u := by omega
  have huL : 1 ≤ L/u := (Nat.le_div_iff_mul_le hu).mpr (by
    have := (Nat.le_mul_of_pos_left (4*u) (by omega : 0 < 384 + 4*u)).trans hL
    omega)
  have ht : L < t*(4*u) := by
    rw [← mul_assoc, ← Nat.div_lt_iff_lt_mul hu]
    simpa only [pow_succ, t] using Nat.lt_pow_succ_log_self (by decide : 1 < 4) (L/u)
  have ht' : L/(4*u) < t := (Nat.div_lt_iff_lt_mul hu').mpr ht
  exact ⟨(Nat.le_div_iff_mul_le hu).mp (Nat.pow_log_le_self 4 (by omega)), ht,
    ((Nat.le_div_iff_mul_le hu').mpr hL).trans ht'.le, ht'⟩

/-- At every sufficiently large length, use the origin charge, the explicit
graph at the indicated level, and any ordering of its ports followed by
arbitrary padding. The lower bound counts internal AND/OR gates. -/
theorem explicit_exponential :
    ∃ q : ℕ, 0 < q ∧ ∀ L : ℕ, (384 + 4*q^16) * (4*q^16) ≤ L →
      let n := level q L
      Nonempty (Port (incident n) (Fin q) ↪ Fin L) ∧
      ∀ ports : Port (incident n) (Fin q) ↪ Fin L,
        Monotone (padded (incident n) (charge n) ports) ∧
        ∀ (s : ℕ) (C : MonoCircuit (Fin L) s),
          C.Computes (padded (incident n) (charge n) ports) → 2^(L/(4*q^16)) < s := by
  obtain ⟨q,hq,hard⟩ := dag_exponential
  letI : NeZero q := ⟨hq.ne'⟩
  refine ⟨q,hq,?_⟩
  intro L hL
  let n := level q L
  obtain ⟨hbudget,hpad,hn,hratio⟩ := fit (pow_pos hq 16) hL
  have size : Fintype.card (Port (incident n) (Fin q)) ≤ Fintype.card (Fin L) := by
    rw [Fintype.card_fin]
    exact (port_count n q).trans hbudget
  refine ⟨Function.Embedding.nonempty_of_card_le size,?_⟩
  intro ports
  refine ⟨padded_monotone (incident n) (charge n) ports,?_⟩
  intro s C hc
  by_contra! hs
  have h := hard n (Nat.le_trans (Nat.le_add_right _ _) hn) _
    (asPaddedDag (incident n) (charge n) (even n) (charged n) ports C hc)
  rw [arc_count,vertex_count] at h
  exact h.not_ge (room hn hpad.le (hs.trans (Nat.pow_le_pow_right (by decide) hratio.le)))

end PCL.Walsh

