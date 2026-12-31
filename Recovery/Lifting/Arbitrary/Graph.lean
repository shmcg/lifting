import Lifting.Arbitrary.Basic

/-! # A graph-theoretic form of the criterion

Regularity means that degrees are constant separately on each side. For
connectivity we take the equivalence closure of directed row-to-column edges.
The closure allows traversal in both directions, including paths of length zero.
-/

open Finset Relation
open scoped BigOperators
namespace Arbitrary
variable {X Y : Type} [Fintype X] [Fintype Y] (G : Gadget X Y)

namespace Gadget

def rowDegree (b : Bool) (x : X) : ℕ := #{y | G.g x y = b}

def colDegree (b : Bool) (y : Y) : ℕ := #{x | G.g x y = b}

def arc (b : Bool) : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inr y => G.g x y = b
  | _, _ => False

end Gadget

def Biregular (b : Bool) : Prop :=
  (∀ x z, G.rowDegree b x = G.rowDegree b z) ∧
  (∀ y t, G.colDegree b y = G.colDegree b t)

def FiberConnected (b : Bool) : Prop := ∀ s t, EqvGen (G.arc b) s t

/-- Both color classes are biregular and connected on the full bipartition. -/
def Combinatorial : Prop := ∀ b, Biregular G b ∧ FiberConnected G b

private lemma rows_iff (b : Bool) :
    (∀ x, (𝔼 y, G.dens b x y) = 1) ↔ ∀ x z, G.rowDegree b x = G.rowDegree b z := by
  obtain ⟨x₀,y₀,_⟩ := G.onto b
  let : Nonempty X := ⟨x₀⟩
  let : Nonempty Y := ⟨y₀⟩
  have hm (x : X) : (𝔼 y, G.dens b x y) =
      (G.rowDegree b x : ℝ) / (Fintype.card Y : ℝ) / G.freq b := by
    simp only [Gadget.dens, ← expect_div, Fintype.expect_eq_sum_div_card,
      Gadget.edge, sum_boole, Gadget.rowDegree]
  constructor
  · intro h x z
    have he := (h x).trans (h z).symm
    rwa [hm,hm, div_left_inj₀ (G.freq_pos b).ne',
      div_left_inj₀ (by positivity : (Fintype.card Y : ℝ) ≠ 0), Nat.cast_inj] at he
  · intro h x
    have he (z : X) : (𝔼 y, G.dens b z y) = 𝔼 y, G.dens b x y := by
      rw [hm,hm,h z x]
    simpa only [he, Fintype.expect_const] using G.dens_mean b

theorem regular_iff_biregular : Regular G ↔ ∀ b, Biregular G b := by
  constructor
  · intro h b
    exact ⟨(rows_iff G b).mp (G.row b), (rows_iff G.flip b).mp (G.flip.row b)⟩
  · intro h
    constructor
    · exact fun b => (rows_iff G b).mpr (h b).1
    · intro b y
      simpa only [G.flip_dens] using (rows_iff G.flip b).mpr (h b).2 y

omit [Fintype X] [Fintype Y] in
theorem connected_iff_fiberConnected (b : Bool) : Connected G b ↔ FiberConnected G b := by
  constructor
  · classical
    intro h s t
    let f : X ⊕ Y → ℝ := fun v => if EqvGen (G.arc b) s v then 1 else 0
    have he (x : X) (y : Y) (e : G.g x y = b) : f (.inl x) = f (.inr y) := by
      have p : EqvGen (G.arc b) (.inl x) (.inr y) := .rel _ _ e
      have iff' : EqvGen (G.arc b) s (.inl x) ↔ EqvGen (G.arc b) s (.inr y) :=
        ⟨fun q => .trans _ _ _ q p, fun q => .trans _ _ _ q (.symm _ _ p)⟩
      simp only [f, iff']
    have hs := h (fun x => f (.inl x)) (fun y => f (.inr y)) he
    obtain ⟨x₀,y₀,_⟩ := G.onto b
    have hc (v : X ⊕ Y) : f v = f (.inr y₀) := by
      cases v with
      | inl x => exact hs x y₀
      | inr y => exact (hs x₀ y).symm.trans (hs x₀ y₀)
    have ht := (hc s).trans (hc t).symm
    by_contra hn
    simp [f, EqvGen.refl, hn] at ht
  · intro h u v he x y
    let f : X ⊕ Y → ℝ := Sum.elim u v
    have hc (s t : X ⊕ Y) (p : EqvGen (G.arc b) s t) : f s = f t := by
      induction p with
      | rel s t e =>
        cases s <;> cases t <;> simp only [Gadget.arc] at e
        exact he _ _ e
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    exact hc (.inl x) (.inr y) (h _ _)

theorem good_iff_combinatorial : Good G ↔ Combinatorial G := by
  rw [Good, regular_iff_biregular]
  exact ⟨fun h b => ⟨h.1 b, (connected_iff_fiberConnected G b).mp (h.2 b)⟩,
    fun h => ⟨fun b => (h b).1, fun b => (connected_iff_fiberConnected G b).mpr (h b).2⟩⟩

end Arbitrary
