import RR.Pack
import RR.Shrink
import RR.Decay
import CslibFrontier.Foundations.Data.Nat.Clog

/-!
# Sharper separation and disjoint-change bounds

Track a decreasing natural number potential for the downward closure of the
Fourier support. Every restriction fixes just one bit at zero. Once the
potential runs out, the second polynomial vanishes, so the chosen coordinates
cover all its initially nonzero singleton inputs.
-/

namespace RR

open Cslib Cslib.BitString Finset

section Cover

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

private theorem potentialCover (Φ : ((ι → Bool) → ℝ) → ℕ)
    (hstep : ∀ {U V : (ι → Bool) → ℝ}, U ∈ lowDegree ℝ ι d →
      (∀ x, U x * V x = 0) → U (fun _ => false) ≠ 0 → (∃ y, V y ≠ 0) →
      ∃ j : ι, Φ (fun x => V (({j} : Finset ι).piecewise (fun _ => false) x)) < Φ V)
    {U V : (ι → Bool) → ℝ} (hU : U ∈ lowDegree ℝ ι d)
    (hd : ∀ x, U x * V x = 0) (h0 : U (fun _ => false) ≠ 0) :
    ∃ A : Finset ι, #A ≤ Φ V ∧ ∀ i, V (fun j => decide (j = i)) ≠ 0 → i ∈ A := by
  generalize he : Φ V = n
  induction n using Nat.strong_induction_on generalizing U V with
  | ind n ih =>
    by_cases hne : ∃ y, V y ≠ 0
    · obtain ⟨j, hj⟩ := hstep hU hd h0 hne
      rw [he] at hj
      have hU' := piecewise_mem_lowDegree hU ({j} : Finset ι) (fun _ => false)
      obtain ⟨A, hA, hcov⟩ := ih _ hj hU' (fun x => hd _) (by rwa [piecewise_same]) rfl
      refine ⟨insert j A, ?_, ?_⟩
      · exact (card_insert_le _ _).trans (by omega)
      · intro i hi
        by_cases hij : i = j
        · exact mem_insert.mpr (.inl hij)
        · have hx : ({j} : Finset ι).piecewise (fun _ => false) (fun a => decide (a = i)) =
              fun a => decide (a = i) := by
            funext a
            by_cases ha : a = j
            · simp [ha, Ne.symm hij]
            · simp [ha]
          exact mem_insert_of_mem (hcov i (by rwa [hx]))
    · exact ⟨∅, by simp, fun i hi => (hne ⟨_, hi⟩).elim⟩

end Cover

private theorem initialSize {m d : ℕ} (hm : m ≤ 2*d^4) :
    (m+1)^d ≤ 2^((4*Nat.clog 2 (d+1)+2)*d) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have h : d + 1 ≤ 2 ^ Nat.clog 2 (d+1) := Nat.le_pow_clog (by decide) _
  have h' : (d+1)^4 ≤ (2 ^ Nat.clog 2 (d+1))^4 := Nat.pow_le_pow_left h _
  have h'' : 0 < (d+1)^4 := by positivity
  have h''' := Nat.pow_le_pow_left (show d ≤ d+1 by omega) 4
  rw [pow_add, mul_comm 4, pow_mul, show 2^2 = 4 by decide]
  omega

private theorem potentialBound {d : ℕ} (hp : 0 < d) (l : ℕ) :
    4*(16*d^2)*((4*l+2)*d+1) ≤ 2^12*d^3*(l+1) := by
  have h : (4*l+2)*d+1 ≤ (4*l+4)*d := by
    rw [add_mul, add_mul]
    omega
  calc
    _ ≤ 4*(16*d^2)*((4*l+4)*d) := Nat.mul_le_mul_left _ h
    _ = 256*d^3*(l+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Counting the entire shadow instead of a disjoint family improves the
fourth power of degree to a cubic bound times a logarithm. -/
theorem separateSharp {m d : ℕ} {U V : BitString m → ℝ}
    (hU : U ∈ lowDegree ℝ (Fin m) d) (hV : V ∈ lowDegree ℝ (Fin m) d)
    (hd : ∀ x, U x * V x = 0) (h0 : U (fun _ => false) ≠ 0)
    (h1 : ∀ i : Fin m, V (fun j => decide (j = i)) ≠ 0) (hp : 0 < d) :
    m ≤ 2^12*d^3*(Nat.clog 2 (d+1)+1) := by
  let l := Nat.clog 2 (d+1)
  obtain ⟨Φ, hmono, hbound, hdrop⟩ :=
    decay (16*d^2) ((4*l+2)*d) (by positivity)
  let Ψ : (BitString m → ℝ) → ℕ := fun v => Φ (shadow v).card
  have hstep {u v : BitString m → ℝ} (hu : u ∈ lowDegree ℝ (Fin m) d)
      (he : ∀ x, u x * v x = 0) (hz : u (fun _ => false) ≠ 0)
      (hne : ∃ y, v y ≠ 0) :
      ∃ j : Fin m, Ψ (fun x => v (({j} : Finset (Fin m)).piecewise (fun _ => false) x)) <
        Ψ v := by
    obtain ⟨j, hj⟩ := shrink hu he hz hne
    refine ⟨j, hdrop _ _ (shadow_pos hne) ?_⟩
    rw [← Nat.mul_assoc 4 16, show 4*16 = 64 by decide]
    exact hj
  obtain ⟨A, hA, hcov⟩ := potentialCover Ψ hstep hU hd h0
  have he : A = univ := eq_univ_of_forall fun i => hcov i (h1 i)
  rw [he, card_univ, Fintype.card_fin] at hA
  have hinit := shadow_le hV
  rw [Fintype.card_fin] at hinit
  have hsize := hinit.trans (initialSize (separate hU hV hd h0 h1))
  exact hA.trans ((hmono hsize).trans (hbound.trans (potentialBound hp l)))

private theorem packSharp_arith {K n : ℕ}
    (hn : n/4 ≤ 2^12*(4*K+8)^3*(Nat.clog 2 (4*K+8+1)+1)) :
    n ≤ 2^30*(K+1)^3*(Nat.clog 2 (K+1)+1) := by
  let l := Nat.clog 2 (K+1)
  have hl : Nat.clog 2 (4*K+8+1)+1 ≤ 5*(l+1) := by
    have h := (Nat.clog_mono_right 2 (show 4*K+8+1 ≤ 16*(K+1) by omega)).trans
      (Nat.clog_mul_le 2 16 (K+1))
    rw [show Nat.clog 2 16 = 4 by decide] at h
    unfold l
    omega
  have hq : n/4 ≤ 10485760 * ((K+1)^3*(l+1)) := by
    calc
      _ ≤ 2^12*(8*(K+1))^3*(5*(l+1)) :=
        hn.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hl)
      _ = _ := by ring
  have hp : 0 < (K+1)^3*(l+1) := by positivity
  rw [Nat.mul_assoc]
  change n ≤ 2^30 * ((K+1)^3*(l+1))
  norm_num
  omega

/-- Recover low-degree polynomials on a quarter of the disjoint changes,
then use the sharper separation estimate. -/
theorem pack_of_witness_sharp {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : Finset ι → Bool} {K : ℕ} (w : Witness ℝ f K) :
    PackBound f (2^30*(K+1)^3*(Nat.clog 2 (K+1)+1)) := by
  intro W n A hc hp
  apply packSharp_arith
  by_cases h : 4*K+8 ≤ n/4
  · let φ : Finset (Fin n) → Finset ι := fun S => W ∪ S.biUnion A
    have hs (i : Fin n) : (f ∘ φ) {i} ≠ (f ∘ φ) ∅ := by
      simpa [φ] using (hc i).2
    have hm : 4 * (n / 4) ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    obtain ⟨U, V, hU, hV, hd, h0, h1⟩ :=
      recover (w.submatrix φ (collapse_inter W A hp)) hs hm h
    exact separateSharp hU hV hd h0 h1 (by omega)
  · have hpow : 4*K+8 ≤ (4*K+8)^3 := Nat.le_self_pow (by decide) _
    rw [Nat.mul_add, Nat.mul_one]
    omega

end RR
