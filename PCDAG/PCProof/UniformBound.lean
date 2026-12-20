import PCProof.UniformLengths
import PCProof.Uniform
import PCProof.Tseitin
import PCProof.Lifting

/-!
# Exponential lower bounds for a single explicit predicate on padded strings

The exponent is linear in the *entire length*, including two rails per bit
of the graph and charges, all local tables, and padding. The expander and
hard charge witness appear only in the proof. The predicate takes both as
input and uses a Cartesian square to amortize the dense incidence table.
-/

namespace PCL.Uniform

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

abbrev Bits (a q : ℕ) := Port (Vtx a) (Edge a) (Grid a) (Fin q) 100352

lemma length (a q : ℕ) : Fintype.card (Bits a q) = a*a * blockSize q := by
  rw [length_eq, grid_count]
  simp only [Edge,Vtx,Fintype.card_prod,Fintype.card_fin,blockSize]
  generalize q^100352 = b
  ring

def family {L a q : ℕ} (ports : Bits a q ↪ Fin L) : (Fin L → Prop) → Prop :=
  padded Square.star edgeOrder ports

/-- For every sufficiently large length, any injection of the active ports
into the input positions gives a monotone function with an exponential bound
on its number of internal binary AND / OR gates. -/
theorem explicit_exponential :
    ∃ q : ℕ, 0 < q ∧ ∀ L ≥ threshold q,
      let a := Nat.sqrt (L / blockSize q)
      Nonempty (Bits a q ↪ Fin L) ∧
      ∀ ports : Bits a q ↪ Fin L, Monotone (family ports) ∧
        ∀ (s : ℕ) (C : MonoCircuit (Fin L) s), C.Computes (family ports) →
          2^(L / (blockSize q * 4)) < s := by
  obtain ⟨q,hq,lift⟩ := lifting_reciprocal 4718592 (by decide)
  letI : NeZero q := ⟨hq.ne'⟩
  refine ⟨q,hq,?_⟩
  intro L hL
  let a := Nat.sqrt (L / blockSize q)
  have hd := blockSize_pos q
  have hca : blockSize q + 2 ≤ a := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hd).mpr hL)
  obtain ⟨hlen,hexp,hpow⟩ := sizes (a := a) (L:=L) hd hca rfl
  have ha : 0 < a := by omega
  have hmul : a ≤ a*a := Nat.le_mul_of_pos_right _ ha
  have hv : 4 ≤ Fintype.card (Grid a) := by rw [grid_count]; omega
  letI : Nonempty (Grid a) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨A,he,hm,hg⟩ := Square.exists_star a ha
  obtain ⟨charge,ho,hard⟩ := choose_charge (Square.star A) hv hg
  refine ⟨Function.Embedding.nonempty_of_card_le (by rw [length,Fintype.card_fin]; exact hlen), ?_⟩
  intro ports
  refine ⟨padded_monotone _ _ _, ?_⟩
  intro s C computes
  by_contra! hs
  have hs' : L+s ≤ 2 ^ Fintype.card (Wire a) := by
    rw [wire_count]
    exact (Nat.add_le_add_left (hs.trans (Nat.pow_le_pow_right (by decide) hexp)) L).trans hpow
  have hn : 2*4718592 ≤ Fintype.card (Wire a) := by rw [wire_count]; omega
  have P := lift (Wire a) (Grid a) ℚ (Tseitin (Square.star A) charge) _ hn hs'
      (asPaddedDag Square.star edgeOrder A charge hm he ho ports C computes)
  rw [wire_count, Nat.mul_div_cancel_left _ (by decide : 0 < 4718592)] at P
  exact hard P

end PCL.Uniform

namespace PCL.Uniform

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Pure arithmetic indexing into the initial segment of the input.
Every length admits this layout, including the case of no active ports. -/
def positions (q L : ℕ) : Bits (Nat.sqrt (L / blockSize q)) q ↪ Fin L := by
  let a := Nat.sqrt (L / blockSize q)
  let e := layout (n := 48*a) (b := 1024) (q := q) (d := 100352)
  apply e.toEmbedding.trans
  apply Fin.castLEEmb
  have h : Fintype.card (Bits a q) ≤ L := by
    rw [length]
    exact (Nat.le_div_iff_mul_le (blockSize_pos q)).mp (Nat.sqrt_le _)
  rwa [Fintype.card_congr e, Fintype.card_fin] at h

/-- A fixed predicate for each alphabet size and length. -/
def language (q L : ℕ) : (Fin L → Prop) → Prop := family (positions q L)

/-- Exponential lower bound for the canonical encoding, for all large
lengths, with every bit counted. -/
theorem exponential :
    ∃ q : ℕ, 0 < q ∧ (∀ L, Monotone (language q L)) ∧
      ∀ L ≥ threshold q, ∀ (s : ℕ) (C : MonoCircuit (Fin L) s),
        C.Computes (language q L) → 2^(L / (blockSize q * 4)) < s := by
  obtain ⟨q,hq,h⟩ := explicit_exponential
  exact ⟨q,hq,fun L => padded_monotone _ _ (positions q L),
    fun L hL => ((h L hL).2 (positions q L)).2⟩

end PCL.Uniform
