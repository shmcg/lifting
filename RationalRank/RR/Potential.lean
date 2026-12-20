import RR.Star
import RR.Bounds
import RR.Detect
import RR.Decay

/-!
# Paying for failures

For each color use the minimum number of interval labels for all its largest stars.
Multiplying this count by a power of a fixed base folds the separate phases into a
single integer. Whenever the largest star shrinks this integer falls by at least half.
-/
namespace RR
open Finset
variable {𝔽 : Type} [Field 𝔽] {ι : Type} [DecidableEq ι] {f : Finset ι → Bool} {c : Bool}
  {Y Z : Finset ι} {Ω Ω' : Finset (Finset ι)} {b t K β : ℕ}

lemma top_exists (hb : PackBound f b) (hx : ∃ X ∈ Ω, Y ⊆ X ∧ f X = c) :
    ∃ t, TopSize f Y Ω c t := by
  classical
  obtain ⟨X,hX,hY,hc⟩ := hx
  have h : Active f Y Ω c 0 := ⟨X, X, hY, hX, Subset.rfl, hc, Fin.elim0,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  refine ⟨_, Nat.findGreatest_spec (Nat.zero_le b) h, fun n hn => Nat.le_findGreatest ?_ hn⟩
  obtain ⟨U, T, _, _, _, _, A, ha, hp⟩ := hn
  exact hb U n A (fun i => (ha i).1) hp

def cap (K b : ℕ) := 2 ^ ((K+2)*(b+1))

structure Score (f : Finset ι → Bool) (Y : Finset ι) (Ω : Finset (Finset ι))
    (K b : ℕ) (c : Bool) where
  size : ℕ
  C : Finset (Finset ι)
  top : TopSize f Y Ω c size
  size_le : size ≤ b
  cover : Covers f Y Ω c size C
  best : ∀ D, Covers f Y Ω c size D → C.card ≤ D.card
  small : C.card ≤ cap K b

namespace Score
variable (s : Score f Y Ω K b c) (s' : Score f Z Ω' K b c)
def weight := (2 * cap K b)^s.size * s.C.card

lemma nonempty : s.C.Nonempty := by
  obtain ⟨U,T,hu,ht,hs⟩ := s.top.1
  obtain ⟨D,hd,_⟩ := s.cover U T hu ht hs
  exact ⟨D,hd⟩

lemma weight_pos : 0 < s.weight := by
  have h := card_pos.mpr s.nonempty
  unfold weight cap
  positivity

lemma weight_le : s.weight ≤ 2 ^ phaseLog K b := by
  unfold phaseLog
  rw [Nat.mul_comm (b+1), pow_mul, pow_succ' 2 ((K+2)*(b+1)), pow_succ]
  change _ ≤ (2 * cap K b)^b * (2 * cap K b)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by unfold cap; positivity) s.size_le)
    (by have := s.small; omega)

lemma size_mono (hy : Y ⊆ Z) (ho : Ω' ⊆ Ω) : s'.size ≤ s.size := by
  obtain ⟨U,T,hu,ht,hs⟩ := s'.top.1
  exact s.top.2 _ ⟨U,T,hy.trans hu,ho ht,hs⟩

lemma half (hs : s'.size < s.size) : 2*s'.weight ≤ s.weight := by
  have hc := card_pos.mpr s.nonempty
  calc
    _ = (2*cap K b)^s'.size * (2*s'.C.card) := mul_left_comm _ _ _
    _ ≤ (2*cap K b)^s'.size * (2*cap K b) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ s'.small)
    _ = (2*cap K b)^(s'.size+1) := (pow_succ _ _).symm
    _ ≤ (2*cap K b)^s.size := Nat.pow_le_pow_right (by unfold cap; positivity) hs
    _ ≤ _ := Nat.le_mul_of_pos_right _ hc

lemma mono (hy : Y ⊆ Z) (ho : Ω' ⊆ Ω) : s'.weight ≤ s.weight := by
  rcases (s.size_mono s' hy ho).lt_or_eq with h | h
  · have := s.half s' h
    omega
  · unfold weight
    rw [h]
    apply Nat.mul_le_mul_left
    apply s'.best
    rw [h]
    exact fun U T hu ht => s.cover U T (hy.trans hu) (ho ht)

lemma progress (hb : 0 < β) (Q : Finset ι)
    (hy : Y ⊆ Z) (ho : Ω' ⊆ Ω) (hn : ∀ X ∈ Ω', ¬ Q ⊆ X)
    (hQ : s.C.card ≤ 4*β*(s.C.filter fun D => Q ⊆ D).card) :
    4*β*s'.weight + s.weight ≤ 4*β*s.weight := by
  rcases (s.size_mono s' hy ho).lt_or_eq with h | h
  · have hh := s.half s' h
    have h1 := Nat.mul_le_mul_left (4*β) hh
    have h2 := Nat.mul_le_mul_right s.weight (show 2 ≤ 4*β by omega)
    linarith
  · have hc : s'.C.card ≤ (s.C.filter fun D => ¬Q ⊆ D).card := by
      apply s'.best
      rw [h]
      intro U T hu ht hs
      obtain ⟨D,hd,hs'⟩ := s.cover U T (hy.trans hu) (ho ht) hs
      exact ⟨D, mem_filter.mpr ⟨hd, fun he => hn T ht (he.trans hs'.1)⟩, hs'⟩
    have hp := card_filter_add_card_filter_not (s := s.C) (fun D => Q ⊆ D)
    have h1 := Nat.mul_le_mul_left (4*β) hc
    have h2 := congrArg (4*β*·) hp
    rw [Nat.mul_add] at h2
    have hl : 4*β*s'.C.card + s.C.card ≤ 4*β*s.C.card := by omega
    unfold weight
    rw [h, mul_left_comm (4*β), mul_left_comm (4*β) _ s.C.card, ← mul_add]
    exact Nat.mul_le_mul_left _ hl

lemma useful (D : Finset ι) (hD : D ∈ s.C) : ∃ U, Y ⊆ U ∧ f (Y ∪ (D ∩ U)) = c := by
  by_contra h
  have he : Covers f Y Ω c s.size (s.C.erase D) := by
    intro U T hu ht hs
    obtain ⟨E,he,hE⟩ := s.cover U T hu ht hs
    refine ⟨E, mem_erase.mpr ⟨?_,he⟩, hE⟩
    rintro rfl
    exact h ⟨U,hu,hE.2 _ subset_union_right (union_subset hu inter_subset_right)⟩
  exact (card_erase_lt_of_mem hD).not_ge (s.best _ he)

variable [Fintype ι]

lemma query (w : Witness 𝔽 f K) (hb : 0 < β) (hl : Load f β) (hc : c ≠ f Y) :
    ∃ Q : Finset ι, Q.Nonempty ∧ Disjoint Y Q ∧ Detect w Y (queryFactors K β) Q ∧
      s.C.card ≤ 4*β*(s.C.filter fun D => Q ⊆ D).card := by
  classical
  have aux (D : Finset ι) (hd : D ∈ s.C) : ∃ A, Minimal f Y A ∧ A ⊆ D := by
    obtain ⟨U,_,hu⟩ := s.useful D hd
    obtain ⟨A,ha,hb⟩ := exists_minimal_change (hu ▸ hc : f (Y ∪ (D ∩ U)) ≠ f Y)
    exact ⟨A,ha,hb.trans inter_subset_left⟩
  choose! A ha hsub using aux
  obtain ⟨Q,hq,hd,hm,hp⟩ := popular_detect w hb hl Y s.C A s.nonempty ha
  refine ⟨Q,hq,hd,hm,hp.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro D hD
  obtain ⟨h1,h2⟩ := mem_filter.mp hD
  exact mem_filter.mpr ⟨h1, h2.trans (hsub D h1)⟩
end Score
end RR
