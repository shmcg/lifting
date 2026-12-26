module

public import Lifting.FourBit.Signed.Selector
public import Lifting.FourBit.Signed.Distances

/-!
# Simulating a nine-address selector inside the four-bit lift

Exactly one coordinate per block reads Alice's selected bit. Bob can prescribe
the output on every other coordinate, so the simulation shifts the Hamming
weight by any fixed integer between zero and the number of unused positions.
-/

@[expose] public section

namespace FourBit.Signed

open Finset SOSLift.Gadget

private lemma read_bit (x b : Bool) :
    bit (if x then 0 else 1) (if b then 1 else 2) = decide (x = b) := by
  cases x <;> cases b <;> decide

private lemma set_bit (x b : Bool) :
    bit (if x then 0 else 1) (if b then 0 else 3) = b := by
  cases x <;> cases b <;> decide

/-- The embeddings of the two players' inputs are independent. Only Bob needs
to know the positions of the active addresses and the extra true outputs. -/
theorem simulate {m n a : ℕ} (hn : 9*m ≤ n) (ha : a+m ≤ n) :
    ∃ (u : (Fin m → Fin 9 → Bool) → Word n) (v : (Fin m → Fin 9 × Bool) → Word n),
      ∀ x y, weight (word (u x) (v y)) = a + weight (selWord x y) := by
  classical
  obtain ⟨e⟩ : Nonempty ((Fin m × Fin 9) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hn)
  let active (y : Fin m → Fin 9 × Bool) : Fin m ↪ Fin n :=
    ⟨fun i => e (i, (y i).1), fun _ _ h => congrArg Prod.fst (e.injective h)⟩
  have reserve (y : Fin m → Fin 9 × Bool) :
      ∃ t ⊆ univ \ univ.map (active y), t.card = a := by
    apply exists_subset_card_eq
    rw [card_sdiff_of_subset (subset_univ _), card_map, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  choose t ht hcard using reserve
  let data (x : Fin m → Fin 9 → Bool) :=
    Function.extend e (fun ij => x ij.1 ij.2) (fun _ => true)
  let u (x : Fin m → Fin 9 → Bool) : Word n := fun p => if data x p then 0 else 1
  let v (y : Fin m → Fin 9 × Bool) : Word n :=
    Function.extend (active y) (fun i => if (y i).2 then 1 else 2)
      (fun p => if p ∈ t y then 0 else 3)
  refine ⟨u, v, fun x y => ?_⟩
  let good := univ.filter (fun i => selWord x y i)
  have disj (p : Fin n) (hp : p ∈ t y) : p ∉ univ.map (active y) :=
    (mem_sdiff.mp (ht y hp)).2
  have hmap : good.map (active y) ⊆ univ.map (active y) :=
    map_subset_map.mpr (subset_univ _)
  have he : univ.filter (fun p => word (u x) (v y) p) = t y ∪ good.map (active y) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases hp : ∃ i, active y i = p
    · obtain ⟨i, rfl⟩ := hp
      have hnt : active y i ∉ t y :=
        fun hi => disj _ hi ((mem_map' (active y)).mpr (mem_univ i))
      rw [or_iff_right hnt, mem_map', word]
      unfold u v
      rw [(active y).injective.extend_apply]
      have hdata : data x (active y i) = x i (y i).1 :=
        e.injective.extend_apply _ _ (i, (y i).1)
      rw [hdata, read_bit]
      unfold good
      rw [mem_filter, and_iff_right (mem_univ i)]
      rfl
    · have hng : p ∉ good.map (active y) := by
        intro hg
        obtain ⟨i, _, hi⟩ := mem_map.mp hg
        exact hp ⟨i,hi⟩
      rw [or_iff_left hng, word]
      unfold u v
      rw [Function.extend_apply' _ _ _ hp]
      simpa only [decide_eq_true_eq] using
        (congrArg (· = true) (set_bit (data x p) (decide (p ∈ t y)))).to_iff
  rw [weight, he, card_union_of_disjoint (disjoint_left.mpr fun p hp hg => disj p hp (hmap hg)),
    hcard, card_map]
  rfl

end FourBit.Signed
