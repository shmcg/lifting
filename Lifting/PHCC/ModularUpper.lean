module

public import Lifting.PHCC.Blocks
public import Lifting.PHCC.Lower
public import Lifting.PHCC.Polynomial

/-! Constructing polynomial-size rectangle circuits from modular intersection tests. -/

@[expose] public section

namespace PHCC
open Finset Filter
open scoped Classical

namespace PolySufficient

variable {X Y A B ι : Type} {n u p W d q s : ℕ}

/-- A function of a constant number of bounded integer statistics can be
looked up by enumerating the possible tuples of their values. -/
private theorem lookup [Fintype ι] (T : ι → A → B → ℕ) (G : A → B → Bool)
    (hW : 2 ≤ W) (hi : Fintype.card ι ≤ W) (hc : q ^ Fintype.card ι ≤ W)
    (hb : ∀ i x y, T i x y < q)
    (ht : ∀ i r, RC p W d (fun x y => decide (T i x y = r)))
    (hs : ∀ x y x' y', (∀ i, T i x y = T i x' y') → G x y = G x' y') :
    RC p W (d+5) G := by
  let accept (v : ι → Fin q) := decide (∃ x y, G x y = true ∧ ∀ i, T i x y = (v i).val)
  let row (v : ι → Fin q) (x : A) (y : B) :=
    decide (∀ i, decide (T i x y = (v i).val) = true) && accept v
  have hrow (v : ι → Fin q) : RC p W (d+2) (row v) :=
    Upper.both hW
      (RC.conj hi (fun i x y => decide (T i x y = (v i).val)) (fun i => ht i _))
      (Upper.constant (accept v))
  have h := Upper.anyOf (by simpa [Fintype.card_fun] using hc :
    Fintype.card (ι → Fin q) ≤ W) row hrow
  convert h using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [row, accept, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · exact fun hx => ⟨fun i => ⟨_,hb i x y⟩,fun _ => rfl,x,y,hx,fun _ => rfl⟩
  · rintro ⟨v,hv,x',y',hG,hv'⟩
    exact (hs x y x' y' (fun i => (hv i).trans (hv' i).symm)).trans hG

private theorem residue_eq (w : A → B → ℕ) (hq : 0 < q)
    (h : ∀ r, RC p W d (fun x y => decide (w x y % q = r % q))) (r : ℕ) :
    RC p W d (fun x y => decide (w x y % q = r)) := by
  by_cases hr : r < q
  · simpa only [Nat.mod_eq_of_lt hr] using h r
  · convert Upper.constant (p := p) (W := W) (d := d) (A := A) (B := B) false using 1
    funext x y
    simp [ne_of_lt (lt_of_lt_of_le (Nat.mod_lt (w x y) hq) (le_of_not_gt hr))]

/-- The row of the gadget table partitions its one-entries into disjoint
rectangles, so a sum of intersection sizes gives the exact weight. -/
private theorem row_decomp [Fintype X] (g : X → Y → Bool)
    (x : Fin n → X) (y : Fin n → Y) :
    gadgetWeight g x y = ∑ a : X,
      bitOverlap (fun i => decide (x i = a)) (fun i => g a (y i)) := by
  unfold gadgetWeight bitOverlap
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (x i)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private theorem row_lookup [Fintype X] (g : X → Y → Bool) (H : ℕ → Bool)
    (hq : 0 < q) (hW : 2 ≤ W) (hx : Fintype.card X ≤ W)
    (hc : q ^ Fintype.card X ≤ W)
    (hz : ∀ r : ℕ, RC p W d (fun x y : Bits n => decide (bitOverlap x y % q = r % q))) :
    RC p W (d+5) (fun (x : Fin n → X) (y : Fin n → Y) => H (gadgetWeight g x y % q)) := by
  let T (a : X) (x : Fin n → X) (y : Fin n → Y) :=
    bitOverlap (fun i => decide (x i = a)) (fun i => g a (y i)) % q
  refine lookup T _ hW hx hc (fun _ _ _ => Nat.mod_lt _ hq) ?_ ?_
  · intro a r
    exact (residue_eq bitOverlap hq hz r).pull
      (fun (x : Fin n → X) i => decide (x i = a)) (fun (y : Fin n → Y) i => g a (y i))
  · intro x y x' y' he
    rw [row_decomp g x y, row_decomp g x' y', sum_nat_mod,
      sum_nat_mod (f := fun a => bitOverlap (fun i => decide (x' i = a)) (fun i => g a (y' i)))]
    exact congrArg (fun v => H (v % q)) (sum_congr rfl (fun i _ => he i))

private theorem xor_id (a b : Bits n) :
    (∑ i, (a i ^^ b i).toNat) + 2 * bitOverlap a b =
       (∑ i, (a i).toNat) + (∑ i, (b i).toNat) := by
  rw [bitOverlap, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by cases a i <;> cases b i <;> decide)

/-- For XOR, local weights modulo 2q and intersection size modulo q suffice.
The identity with twice the intersection also works when q is even. -/
private theorem xor_lookup (g : X → Y → Bool) (hg : IsXorGadget g) (H : ℕ → Bool)
    (hq : 0 < q) (hW : 2 ≤ W) (hc : (2*q)^2 ≤ W) (hd : 3 ≤ d)
    (hz : ∀ r : ℕ, RC p W d (fun x y : Bits n => decide (bitOverlap x y % q = r % q))) :
    RC p W (d+5) (fun (x : Fin n → X) (y : Fin n → Y) =>
      H (gadgetWeight g x y % (2*q))) := by
  obtain ⟨a,b,hg⟩ := hg
  let A (x : Fin n → X) := fun i => a (x i)
  let B (y : Fin n → Y) := fun i => b (y i)
  let wt (z : Bits n) := ∑ i, (z i).toNat
  let T (i : Bool) (x : Fin n → X) (y : Fin n → Y) :=
    if i then (wt (A x) + wt (B y)) % (2*q) else bitOverlap (A x) (B y) % q
  have h2 : 0 < 2*q := by omega
  refine lookup (q := 2*q) T _ hW (by simpa using hW) (by simpa using hc) ?_ ?_ ?_
  · intro i x y
    cases i
    · exact lt_of_lt_of_le (Nat.mod_lt _ hq) (by omega)
    · exact Nat.mod_lt _ h2
  · intro i r
    cases i
    · exact (residue_eq bitOverlap hq hz r).pull A B
    · have hw : Fintype.card (Fin (2*q)) ≤ W := by
        rw [Fintype.card_fin]
        exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hc
      have h := Upper.localMessage (p := p) hw (fun x => ⟨wt (A x) % (2*q), Nat.mod_lt _ h2⟩)
        (fun j y => decide ((j.val + wt (B y)) % (2*q) = r))
      simpa only [T,ite_true,Nat.mod_add_mod] using Upper.up h hd
  · intro x y x' y' he
    have hu : bitOverlap (A x) (B y) ≡ bitOverlap (A x') (B y') [MOD q] := he false
    have hv : wt (A x) + wt (B y) ≡ wt (A x') + wt (B y') [MOD 2*q] := he true
    unfold wt at hv
    rw [← xor_id, ← xor_id] at hv
    have heq := Nat.ModEq.add_right_cancel (hu.mul_left' 2) hv
    simp only [gadgetWeight,hg]
    exact congrArg H heq

/-- Propagate a central period over arbitrary nonnegative multiples. -/
private theorem center_forward {F : ℕ → Bool} (hc : Central F n u q)
    {i j : ℕ} (hi : u ≤ i) (hj : j + u ≤ n) (hle : i ≤ j)
    (hm : i ≡ j [MOD q]) : F i = F j := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hle).mp hm
  have h : j = i + q*k := by omega
  rw [h] at hj ⊢
  clear hk h hm hle
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc] at hj ⊢
    exact (ih (by omega)).trans (hc _ (by omega) hj)

/-- Each residue occurring in the central interval has one well-defined value. -/
private theorem center_table {F : ℕ → Bool} (hc : Central F n u q) :
    ∃ H : ℕ → Bool, ∀ i, u ≤ i → i + u ≤ n → F i = H (i % q) := by
  refine ⟨fun r => decide (∃ j, u ≤ j ∧ j+u ≤ n ∧ j % q = r ∧ F j = true), ?_⟩
  intro i hi hi'
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · exact fun h => ⟨i,hi,hi',rfl,h⟩
  · rintro ⟨j,hj,hj',he,hF⟩
    apply Eq.trans _ hF
    rcases le_total i j with hij | hji
    · exact center_forward hc hi hj' hij he.symm
    · exact (center_forward hc hj hi' hji he).symm

/-- Replace the middle by a fixed bit while preserving both tails. -/
private def tail (F : ℕ → ℕ → Bool) (u : ℕ → ℕ) (b : Bool) (n i : ℕ) :=
  if u n ≤ i ∧ i + u n ≤ n then b else F n i

private theorem tail_circuit [Fintype X] (g : X → Y → Bool)
    (F : ℕ → ℕ → Bool) (u : ℕ → ℕ) (hu : PL u) (b : Bool) :
    ∃ D : ℕ, ∀ᶠ n in atTop, ∀ W, 2*n+2 ≤ W → RC 0 W D (Lift g (tail F u b n) n) := by
  apply poly_upper_linear g (tail F u b) (s := 1) (Or.inl rfl) (by omega) u hu
  refine Eventually.of_forall fun n j h₁ h₂ => ?_
  simp [tail,h₁,show j+u n ≤ n by omega, show u n ≤ j+1 by omega,h₂]

private theorem paste (g : X → Y → Bool) (F : ℕ → ℕ → Bool) (u : ℕ → ℕ)
    (H : ℕ → Bool) (hH : ∀ i, u n ≤ i → i+u n ≤ n → F n i = H (i % q))
    (hW : 2 ≤ W) (h₀ : RC p W d (Lift g (tail F u false n) n))
    (h₁ : RC p W d (Lift g (tail F u true n) n))
    (hm : RC p W d (fun (x : Fin n → X) (y : Fin n → Y) =>
      H (gadgetWeight g x y % q))) :
    RC p W (d+4) (Lift g (F n) n) := by
  have h := RC.neg (Upper.both hW (RC.neg (RC.pad h₀)) (RC.neg (Upper.both hW h₁ hm)))
  convert h using 1
  funext x y
  simp only [Lift,tail]
  by_cases hc : u n ≤ gadgetWeight g x y ∧ gadgetWeight g x y + u n ≤ n
  · simp [hc,hH _ hc.1 hc.2]
  · rw [ite_eq_right hc,ite_eq_right hc]
    cases F n (gadgetWeight g x y) <;> simp

/-- Given all residue tests for intersections, lift an arbitrary central
table for either kind of gadget. -/
private theorem middle [Fintype X] (g : X → Y → Bool) (H : ℕ → Bool)
    (hs : s = 1 ∨ s = 2) (hg : s = 2 → IsXorGadget g)
    (hq : 0 < q) (hW : 2 ≤ W) (hx : Fintype.card X ≤ W)
    (hc : q ^ Fintype.card X ≤ W) (hw : (2*q)^2 ≤ W) (hd : 3 ≤ d)
    (hz : ∀ r : ℕ, RC p W d (fun x y : Bits n => decide (bitOverlap x y % q = r % q))) :
    RC p W (d+5) (fun (x : Fin n → X) (y : Fin n → Y) =>
      H (gadgetWeight g x y % (s*q))) := by
  rcases hs with rfl | rfl
  · rw [one_mul]
    exact row_lookup g H hq hW hx hc hz
  · exact xor_lookup g (hg rfl) H hq hW hw hd hz

end PolySufficient

open PolySufficient

/-- Sufficiency in the polynomial-size modular normal form. The zero
residue family is only required at the same input lengths and moduli. -/
theorem poly_mod_sufficient {X Y : Type} [Fintype X] {g : X → Y → Bool}
    {F : ℕ → ℕ → Bool} {s p : ℕ} (hs : s = 1 ∨ s = 2)
    (hx : s = 2 → IsXorGadget g) (hp : p.Prime)
    (h : PolyNormal F s p) : PolyRect p g F := by
  obtain ⟨u,a,hu,hq,hc,d,C,hz⟩ := h
  obtain ⟨D₀,h₀⟩ := tail_circuit g F u hu false
  obtain ⟨D₁,h₁⟩ := tail_circuit g F u hu true
  let D := D₀+D₁+d+10
  let E := C + Fintype.card X + 2
  refine ⟨D+4,E,?_⟩
  filter_upwards [h₀,h₁,hc,hz,((PL.const 2).mul hq).small,
    eventually_ge_atTop (Fintype.card X)] with n h₀n h₁n hcn hzn hqn hX
  let W := (n+2)^E
  let q := p^(a n)
  have hqpos : 0 < q := pow_pos hp.pos _
  have hsmall : 2*q ≤ n := hqn
  have hw : (n+2)^2 ≤ W := Nat.pow_le_pow_right (by omega) (by unfold E; omega)
  have hw' : 2*n+2 ≤ W := (show 2*n+2 ≤ (n+2)^2 by nlinarith).trans hw
  have hr : (n+2)^C ≤ W := Nat.pow_le_pow_right (by omega) (by unfold E; omega)
  have htable : q ^ Fintype.card X ≤ W :=
    (Nat.pow_le_pow_left (show q ≤ n+2 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by unfold E; omega))
  have hxor : (2*q)^2 ≤ W := (Nat.pow_le_pow_left (by omega) _).trans hw
  obtain ⟨H,hH⟩ := center_table hcn
  have hmid := PolySufficient.middle g H hs hx hqpos (by omega : 2 ≤ W) (by omega)
    htable hxor (by omega : 3 ≤ d+5) (z_residues hqpos hsmall hw (hzn.widen hr))
  refine paste (p := p) (d := D) g F u H hH (by omega : 2 ≤ W) ?_ ?_ ?_
  · exact Upper.up (h₀n W hw').allow (by unfold D; omega)
  · exact Upper.up (h₁n W hw').allow (by unfold D; omega)
  · exact Upper.up hmid (by unfold D; omega)

end PHCC
