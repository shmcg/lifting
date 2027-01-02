module

public import Lifting.PHCC.Central
public import Lifting.PHCC.ProbRank

@[expose] public section

/-!
# Modular lower bounds for majority and the exact middle layer

Every lifted majority or exact-middle profile violates all admissible short
central periods. For the AND lift the lower bound applies to ordinary
circuits with a bottom layer of arbitrary affine parities on the 2n bits.
The geometric hypothesis is for just the chosen characteristic.
-/

namespace PHCC

open Filter

variable {X Y : Type} {g : X → Y → Bool} {p : ℕ}

private theorem no_short_period (hg : DependsOnBoth g) (hp : p.Prime)
    (geo : Geometry p) (F : ℕ → ℕ → Bool)
    (hF : ∀ n u q : ℕ, 0 < q → 4*(u+q) ≤ n → ¬ Central (F n) n u q) :
    ¬ QRect p g F := by
  intro h
  obtain ⟨s, hs, hx⟩ : ∃ s : ℕ, (s = 1 ∨ s = 2) ∧ (s = 2 ↔ IsXorGadget g) := by
    by_cases e : IsXorGadget g
    · exact ⟨2, .inr rfl, by simp [e]⟩
    · exact ⟨1, .inl rfl, by simp [e]⟩
  obtain ⟨u, a, hu, ha, hc⟩ := mod_necessary hg hs hx hp geo h
  have hsize := ((PL.const 4).mul (hu.add ((PL.const s).mul ha))).small
  obtain ⟨n, hn, hn'⟩ := (hsize.and hc).exists
  exact hF n (u n) (s*p^(a n)) (Nat.mul_pos (by omega) (pow_pos hp.pos _)) hn hn'

/-- Majority of any genuine two-party gadget is hard even with MOD p gates. -/
theorem majority_not_qrect (hg : DependsOnBoth g) (hp : p.Prime) (geo : Geometry p) :
    ¬ QRect p g (fun n j => decide ((n+1)/2 ≤ j)) := by
  apply no_short_period hg hp geo
  intro n u q hq hn hc
  have hj := hc ((n+1)/2 - 1) (by omega) (by omega)
  simp only [decide_eq_decide] at hj
  omega

/-- The same conclusion for the single layer at floor(n/2). -/
theorem middle_not_qrect (hg : DependsOnBoth g) (hp : p.Prime) (geo : Geometry p) :
    ¬ QRect p g (fun n j => decide (j = n/2)) := by
  apply no_short_period hg hp geo
  intro n u q hq hn hc
  have hj := hc (n/2) (by omega) (by omega)
  simp only [decide_eq_decide] at hj
  have hh := hj.mp trivial
  omega

/-- The two masks specify an arbitrary subset of all 2n coordinates.
The offset c allows complementation and constants. -/
def affineParity {n : ℕ} (a b : Bits n) (c : Bool) (x y : Bits n) : Bool :=
  decide ((c.toNat + bitOverlap a x + bitOverlap b y) % 2 = 1)

/-- Sending just the first local parity suffices for each affine leaf. -/
theorem affineParity_rect {n W : ℕ} (hw : 2 ≤ W) (a b : Bits n) (c : Bool) :
    RC p W 3 (affineParity a b c) := by
  let msg := fun x : Bits n =>
    (⟨(c.toNat + bitOverlap a x) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)
  let v := fun (t : Fin 2) (y : Bits n) => decide ((t.val + bitOverlap b y) % 2 = 1)
  have h := Upper.localMessage (p := p) (by simpa using hw : Fintype.card (Fin 2) ≤ W) msg v
  convert h using 1
  funext x y
  simp only [affineParity, msg, v, Nat.mod_add_mod]

/-- A parity layer on the original input bits, with AND, NOT and MOD p
above it. OR is available by De Morgan's law. -/
inductive ParityCircuit {n : ℕ} (p W : ℕ) : ℕ → (Bits n → Bits n → Bool) → Prop
  | leaf (d : ℕ) (a b : Bits n) (c : Bool) : ParityCircuit p W d (affineParity a b c)
  | neg {d : ℕ} {f : Bits n → Bits n → Bool} :
      ParityCircuit p W d f → ParityCircuit p W (d+1) (fun x y => !(f x y))
  | conj {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W)
      (f : ι → Bits n → Bits n → Bool) (hs : ∀ i, ParityCircuit p W d (f i)) :
      ParityCircuit p W (d+1) (fun x y => decide (∀ i, f i x y = true))
  | modp {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W) (hp : p ≠ 0)
      (f : ι → Bits n → Bits n → Bool) (hs : ∀ i, ParityCircuit p W d (f i)) :
      ParityCircuit p W (d+1) (fun x y => decide ((∑ i, (f i x y).toNat) % p = 0))
  | pad {d : ℕ} {f : Bits n → Bits n → Bool} :
      ParityCircuit p W d f → ParityCircuit p W (d+1) f

/-- Replacing the entire bottom layer incurs only three extra levels. -/
theorem ParityCircuit.to_rect {n W W' d : ℕ} {f : Bits n → Bits n → Bool}
    (h : ParityCircuit p W d f) (hw : W ≤ W') (h2 : 2 ≤ W') : RC p W' (3+d) f := by
  induction h with
  | leaf d a b c => exact Upper.up (affineParity_rect h2 a b c) (by omega)
  | neg _ ih => exact RC.neg ih
  | conj h f _ ih => exact RC.conj (h.trans hw) f ih
  | modp h hp f _ ih => exact RC.modp (h.trans hw) hp f ih
  | pad _ ih => exact RC.pad ih

/-- Quasipolynomial size, fixed depth and an affine parity layer. -/
def QParityLayer (p : ℕ) : Set Language := {L | ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧
  ∀ᶠ n in atTop, ParityCircuit p (2^(b n)) d (L n)}

theorem parity_layer_to_rect {F : ℕ → ℕ → Bool} (h : intersection F ∈ QParityLayer p) :
    QRect p Bool.and F := by
  obtain ⟨d,b,hb,hc⟩ := h
  refine ⟨3+d, _, hb.add (PL.const 1), ?_⟩
  filter_upwards [hc] with n hn
  exact hn.to_rect (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    (Nat.le_self_pow (by omega) _)

theorem majority_not_parity_layer (hp : p.Prime) (geo : Geometry p) :
    Majority ∉ QParityLayer p :=
  fun h => majority_not_qrect and_dep hp geo (parity_layer_to_rect h)

theorem middle_not_parity_layer (hp : p.Prime) (geo : Geometry p) :
    Middle ∉ QParityLayer p :=
  fun h => middle_not_qrect and_dep hp geo (parity_layer_to_rect h)

/-- In particular, MAJ of pairwise ANDs is outside quasipolynomial-size
AC⁰[3] with arbitrary affine parities on the original inputs. -/
theorem majority_not_ac03_parity (geo : Geometry 3) : Majority ∉ QParityLayer 3 :=
  majority_not_parity_layer Nat.prime_three geo

end PHCC

/-!
# Symmetric query circuits over affine parity leaves

For necessity, substitute the XOR of two strings. For sufficiency, only
the individual coordinates and one extra parity bit are needed. When q
is odd, the two parity classes have separate q-periodic extensions.
-/

namespace PHCC
open Filter Finset

/-- A mask selects a subset of the original coordinates. The offset
allows either convention for the output of a parity gate. -/
def parityBit {n : ℕ} (a : Bits n) (b : Bool) (z : Bits n) : Bool :=
  decide ((b.toNat + bitOverlap a z) % 2 = 1)

/-- An ordinary circuit with at most W affine parities as its inputs. -/
def ParityQuery {n : ℕ} (p W d : ℕ) (f : Bits n → Bool) : Prop :=
  ∃ k ≤ W, ∃ (a : Fin k → Bits n) (b : Bits k) (G : Bits k → Bool),
    QC p W d G ∧ ∀ z, G (fun i => parityBit (a i) (b i) z) = f z

def QParityQuery (p : ℕ) (F : ℕ → ℕ → Bool) : Prop :=
  ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧
    ∀ᶠ n in atTop, ParityQuery p (2^(b n)) d (queryLift (F n) n)

namespace ParityQuery
variable {n k p W d u q : ℕ}

private theorem xor_mask (a x y : Bits n) (S : Finset (Fin n)) :
    (∑ i ∈ S, (a i && (x i ^^ y i)).toNat) ≡
      (∑ i ∈ S, (a i && x i).toNat) + (∑ i ∈ S, (a i && y i).toNat) [MOD 2] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi, Nat.add_add_add_comm]
    exact Nat.ModEq.add (by cases a i <;> cases x i <;> cases y i <;> decide) ih

private theorem parity_substitution (a : Bits n) (b : Bool) :
    (fun x y : Bits n => parityBit a b (fun i => x i ^^ y i)) =
      affineParity a a b := by
  funext x y
  have h := Nat.ModEq.add (Nat.ModEq.refl b.toNat) (xor_mask a x y univ)
  simp only [Nat.ModEq, ← Nat.add_assoc] at h
  simp only [parityBit, affineParity, bitOverlap, h]
  rfl

private theorem substitute {G : Bits k → Bool} (h : QC p W d G)
    (t : Fin k → Bits n → Bits n → Bool) (ht : ∀ i, RC p W 3 (t i)) :
    RC p W (3+d) (fun x y => G (fun i => t i x y)) := by
  induction h with
  | input d i => exact Upper.up (ht i) (by omega)
  | const d b => exact Upper.constant b
  | neg _ ih => exact .neg ih
  | conj hw f _ ih => exact .conj hw (fun j x y => f j (fun i => t i x y)) ih
  | modp hw hp f _ ih => exact .modp hw hp (fun j x y => f j (fun i => t i x y)) ih
  | pad _ ih => exact .pad ih

theorem lift_xor {F : ℕ → Bool} {W' : ℕ} (h : ParityQuery p W d (queryLift F n))
    (hw : W ≤ W') (h2 : 2 ≤ W') : RC p W' (3+d) (Lift Bool.xor F n) := by
  obtain ⟨k, _, a, b, G, hG, he⟩ := h
  let t := fun (j : Fin k) (x y : Bits n) => parityBit (a j) (b j) (fun i => x i ^^ y i)
  have ht : ∀ i, RC p W' 3 (t i) := by
    intro i
    unfold t
    rw [parity_substitution]
    exact affineParity_rect h2 _ _ _
  convert substitute (hG.widen hw) t ht using 1
  funext x y
  exact (he (fun i => x i ^^ y i)).symm

/-- Split a profile by total parity. On the other parity class, use the
value q steps to the right. -/
private def branch (F : ℕ → Bool) (q : ℕ) (b : Bool) (j : ℕ) :=
  if decide (j % 2 = 1) = b then F j else F (j+q)

private theorem branch_period {F : ℕ → Bool} (hc : Central F n u (2*q))
    (hodd : q % 2 = 1) (b : Bool) : Central (branch F q b) n (u+q) q := by
  intro j hj hj'
  have flip : decide ((j+q) % 2 = 1) ≠ decide (j % 2 = 1) := by
    simp only [decide_eq_decide, ne_eq]
    omega
  have he := hc j (by omega) (by omega)
  rw [show j + 2*q = j + q + q by omega] at he
  unfold branch
  split <;> split <;> grind

private def masks (j : Fin (n+1)) (i : Fin n) : Bool :=
  decide (j.val = n ∨ j.val = i.val)

private theorem single_mask (i : Fin n) (z : Bits n) :
    parityBit (masks i.castSucc) false z = z i := by
  have hs : bitOverlap (masks i.castSucc) z = (z i).toNat := by
    unfold bitOverlap
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [masks]
    · intro j _ hj
      simp [masks, Nat.ne_of_lt i.isLt, mt Fin.ext (Ne.symm hj)]
  unfold parityBit
  rw [hs]
  cases z i <;> rfl

private theorem total_mask (z : Bits n) :
    parityBit (masks (Fin.last n)) false z = decide ((∑ i, (z i).toNat) % 2 = 1) := by
  simp [parityBit, masks, bitOverlap]

/-- Select between two ordinary circuits using one more input, the parity
of the original bits. The two branches may be different at each length. -/
private theorem select (F : ℕ → Bool) (G : Bool → ℕ → Bool) (h2 : 2 ≤ W)
    (hn : n+1 ≤ W) (hG : ∀ b, QC p W d (queryLift (G b) n))
    (he : ∀ j, G (decide (j%2=1)) j = F j) :
    ParityQuery p W (d+5) (queryLift F n) := by
  let f := fun (b : Bool) (z : Bits (n+1)) =>
    decide (z (Fin.last n) = b) && queryLift (G b) n (fun i => z i.castSucc)
  have hf : ∀ b, QC p W (d+2) (f b) := fun b =>
    QC.both h2 (QC.test (QC.input d (Fin.last n)) b)
      (QC.pad ((hG b).rename Fin.castSucc))
  have hc := QC.anyOf (by simpa using h2 : Fintype.card Bool ≤ W) f hf
  refine ⟨n+1, hn, masks, fun _ => false, _, hc, ?_⟩
  intro z
  apply Bool.eq_iff_iff.mpr
  simp only [f, queryLift, decide_eq_true_eq, Bool.and_eq_true, single_mask, total_mask]
  simp only [exists_eq_left', he]

/-- One additional global parity suffices even when arbitrary affine
parities are allowed. -/
theorem upper (F : ℕ → Bool) (hq : q = 1 ∨ (p.Prime ∧ ∃ a : ℕ, q = p^a))
    (hc : Central F n u (2*q)) :
    ParityQuery p ((n+p+2)^(u+2*q+2)) 29 (queryLift F n) := by
  let W := (n+p+2)^(u+2*q+2)
  have hw : n+p+2 ≤ W := Nat.le_self_pow (by omega : u+2*q+2 ≠ 0) _
  have h2 : 2 ≤ W := by omega
  have hn : n+1 ≤ W := by omega
  by_cases hodd : q%2 = 1
  · refine select (d := 24) F (branch F q) h2 hn ?_ ?_
    · intro b
      have h := qc_upper (branch F q b) hq (branch_period hc hodd b)
      rw [show u+q+q+2 = u+2*q+2 by omega] at h
      exact h
    · intro j
      simp [branch]
  · rcases hq with rfl | ⟨hp,a,rfl⟩
    · contradiction
    rcases hp.eq_two_or_odd' with rfl | hodd'
    · have hq' : 2*2^a = 1 ∨ (Nat.Prime 2 ∧ ∃ b : ℕ, 2*2^a = 2^b) :=
        .inr ⟨Nat.prime_two, a+1, (pow_succ' 2 a).symm⟩
      exact select F (fun _ => F) h2 hn (fun _ => qc_upper F hq' hc) (fun _ => rfl)
    · exact (hodd (Nat.odd_iff.mp hodd'.pow)).elim

end ParityQuery

variable {p : ℕ} {F : ℕ → ℕ → Bool}

theorem QParityQuery.lift_xor (h : QParityQuery p F) : QRect p Bool.xor F := by
  obtain ⟨d,b,hb,hc⟩ := h
  refine ⟨3+d, _, hb.add (PL.const 1), ?_⟩
  filter_upwards [hc] with n hn
  exact hn.lift_xor (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    (Nat.le_self_pow (by omega) _)

private theorem parity_query_upper (u q : ℕ → ℕ) (hu : PL u) (hq : PL q)
    (hpow : ∀ n, q n = 1 ∨ (p.Prime ∧ ∃ a : ℕ, q n = p^a))
    (hc : ∀ᶠ n in atTop, Central (F n) n (u n) (2*q n)) :
    QParityQuery p F := by
  obtain ⟨b, hb, hw⟩ := ((hu.add ((PL.const 2).mul hq)).add (PL.const 2)).exponential p
  refine ⟨29, b, hb, ?_⟩
  filter_upwards [hw, hc] with n hn hcen
  obtain ⟨k,hk,a,c,G,hG,he⟩ := ParityQuery.upper (F n) (hpow n) hcen
  exact ⟨k, hk.trans hn, a, c, G, hG.widen hn, he⟩

private theorem xor_dep : DependsOnBoth Bool.xor :=
  ⟨⟨false,true,true,by decide⟩,⟨true,false,true,by decide⟩⟩

private theorem xor_type : 2 = 2 ↔ IsXorGadget Bool.xor :=
  ⟨fun _ => ⟨id, id, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- Symmetric quasipolynomial-size circuits with affine parity leaves and
MOD p gates are exactly the profiles of central period 2 times a
polylogarithmic power of p. -/
theorem parity_profile_mod_iff (hp : p.Prime) (geo : Geometry p) (F : ℕ → ℕ → Bool) :
    QParityQuery p F ↔ PrimePeriod F 2 p := by
  refine ⟨fun h => mod_necessary xor_dep (.inr rfl) xor_type hp geo h.lift_xor, ?_⟩
  rintro ⟨u,a,hu,ha,hc⟩
  exact parity_query_upper u _ hu ha (fun n => .inr ⟨hp, a n, rfl⟩) hc

/-- Without MOD gates above the affine parity layer, the only required
central period is two. -/
theorem parity_profile_iff (geo2 : Geometry 2) (geo3 : Geometry 3) (F : ℕ → ℕ → Bool) :
    QParityQuery 0 F ↔ ShortPeriod F 2 := by
  refine ⟨fun h => ph_necessary xor_dep (.inr rfl) xor_type geo2 geo3 h.lift_xor, ?_⟩
  rintro ⟨u,hu,hc⟩
  exact parity_query_upper u _ hu (PL.const 1) (fun _ => .inl rfl) hc

end PHCC
