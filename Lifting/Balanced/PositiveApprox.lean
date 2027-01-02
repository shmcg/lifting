import Lifting.Balanced.PositiveFourier
import Lifting.Balanced.SOSConverse

/-! The Fourier approximation property by itself forces the spectral gap. -/
noncomputable section
open Finset
open scoped BigOperators
namespace Balanced
open Balanced.Positive

lemma Positive.Conical.degree {d n : ℕ} {f : Word n → ℝ} (h : Conical d f) :
    Swap.DegreeLT (d+1) f := by
  induction h with
  | localTerm s hs f _ hm => exact .depends s (Nat.lt_succ_of_le hs) f hm
  | add _ _ hi hj => exact .add hi hj

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem exists_conical_iff_rank (G : Gadget X Y) :
    (∃ p r B : ℝ, 1 < p ∧ p < 2 ∧ 1 < r ∧ 0 < B ∧ ConicalRecovery G r p B) ↔
    2 ≤ (Matrix.of G.g).rank := by
  constructor
  · rintro ⟨p,r,B,hp,_,hr,hB,H⟩
    apply (not_factorable_iff_rank G).mp
    intro hf
    obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (4 * B) hr
    have hr' : 0 < r := by linarith
    obtain ⟨u,v,hu,hv,_,_,_,he⟩ := parity_rectangle G hf (Nat.succ_pos d)
    obtain ⟨q,hq,ha⟩ := H (d+1) d (fun x y => u x * v y)
      (fun _ : Unit => u) (fun _ => v)
      (fun _ x => by rcases hu x with h|h <;> simp [h])
      (fun _ y => by rcases hv y with h|h <;> simp [h]) (by simp)
    simp only [Fintype.sum_unique] at ha
    have hb : normp p u * normp p v ≤ 1 :=
      (mul_le_of_le_one_left (np_nn _ _) (boolean_norm u hu hp)).trans (boolean_norm v hv hp)
    have ht : |fourier (fun z => profile G (fun x y => u x * v y) z - q z) univ| ≤ B/r^d :=
      (single_le_sum (f := fun s => |fourier (fun z => profile G (fun x y => u x * v y) z - q z) s|)
        (fun _ _ => abs_nonneg _) (mem_univ univ)).trans
        (ha.trans (mul_le_of_le_one_right (by positivity) hb))
    have heq := hq.degree.top le_rfl
    simp only [fourier,sub_mul,expect_sub_distrib] at ht he heq
    rw [he,heq,sub_zero,abs_of_pos (by norm_num : (0:ℝ)<1/4),
      le_div_iff₀ (by positivity : 0 < r^d)] at ht
    linarith
  · intro hr
    obtain ⟨p,r,B,hp,hp',hg,hB,_,H⟩ := (exists_positive_fourier_iff_rank G).mpr hr
    exact ⟨p,r,B,hp,hp',hg,hB,H⟩

end Balanced
