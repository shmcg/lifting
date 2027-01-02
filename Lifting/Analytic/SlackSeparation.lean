import Lifting.Analytic.SlackShift
import Lifting.Analytic.SlackLinear

/-!
# Independent upward errors versus a common slack shift

Corollary 8.7 of *Analytic Recovery and Degree-to-Rank Lifting with
Constant-Size Gadgets*. All matrices below include **every** cut of 4n
vertices. For an odd n the unshifted slack is ((∑ zᵢ)²−1)/4.

The common shift lower bound uses the proved middle-layer functional, with
root degree below ⌊n/4⌋ sufficient for an exponential bound. The independent
error lower bound uses the XOR submatrix and gives n/2, which suffices for
the order of growth without invoking a singular-value perturbation theorem.
-/
noncomputable section
namespace CliquePSD
open CliqueLP
open scoped Classical

variable {n r : ℕ}

/-- Minimum order of a real PSD factorization, used on nonnegative matrices. -/
def psdRank (T : Choice n → Cut n → ℝ) := sInf {r | Factors T r}

/-- Minimum PSD rank when each slack entry may increase by an independently
chosen amount between 0 and (1−1/n²)/4. -/
def independentRank (n : ℕ) := sInf {r | ApproxOrder n r}

lemma min_psd (T : Choice n → Cut n → ℝ) (h : ∀ x y, 0 ≤ T x y) :
    IsLeast {r | Factors T r} (psdRank T) :=
  ⟨Nat.sInf_mem (s:={r | Factors T r}) ⟨_, diagonal_upper T h⟩,fun _ hr => Nat.sInf_le hr⟩

lemma min_order (ho : Odd n) (hn : 1 ≤ n) :
    IsLeast {r | ApproxOrder n r} (independentRank n) :=
  ⟨Nat.sInf_mem (s:={r | ApproxOrder n r}) ⟨_, entry_upper ho hn⟩,
    fun _ hr => Nat.sInf_le hr⟩

theorem min_entrywise (ho : Odd n) (hn : 1 ≤ n) :
    IsLeast {r | ∃ T : Choice n → Cut n → ℝ, Entrywise T ∧ psdRank T = r}
      (independentRank n) := by
  have hm := min_order ho hn
  have good (T : Choice n → Cut n → ℝ) (ht : Entrywise T) :
      IsLeast {r | Factors T r} (psdRank T) :=
    min_psd T (fun x y => (H_nonneg _ _).trans (ht x y).1)
  constructor
  · obtain ⟨T,ht,hf⟩ := hm.1
    exact ⟨T,ht,le_antisymm ((good T ht).2 hf) (hm.2 ⟨T,ht,(good T ht).1⟩)⟩
  · intro r hr
    obtain ⟨T,ht,rfl⟩ := hr
    exact hm.2 ⟨T,ht,(good T ht).1⟩

/-- Two-sided linear bounds for every odd n ≥ 3. -/
theorem independent_linear (ho : Odd n) (hn : 3 ≤ n) :
    n ≤ 2 * independentRank n ∧ independentRank n ≤ 3*n + 1 :=
  let hm := min_order ho (by omega)
  ⟨entry_lower ho hn hm.1,hm.2 (entry_upper ho (by omega))⟩

/-- The full odd-clique slack separation. The two ranks use the same allowed
additive error. The first is Θ(n), the second exp(Θ(n)). -/
theorem slack_separation :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n, N ≤ n → Odd n →
      IsLeast {r | ∃ T : Choice n → Cut n → ℝ,
        (∀ x y, H x y ≤ T x y ∧ T x y ≤ H x y + (1 - 1/(n:ℝ)^2)/4) ∧
        psdRank T = r} (independentRank n) ∧
      n ≤ 2 * independentRank n ∧ independentRank n ≤ 3*n + 1 ∧
      Real.exp (c*n) ≤ psdRank (shifted (n:=n)) ∧
      psdRank (shifted (n:=n)) ≤ 4^n := by
  obtain ⟨c,hc,N,h⟩ := shift_lower
  refine ⟨c,hc,max 3 N,?_⟩
  intro n hn ho
  have hn' : 1 ≤ n := by omega
  have hm := min_psd (shifted (n:=n))
    (fun x y => add_nonneg (H_nonneg x y) (allowance_nonneg hn'))
  obtain ⟨hl,hu⟩ := independent_linear ho (by omega)
  exact ⟨min_entrywise ho hn',hl,hu,h n (by omega) ho _ hm.1,hm.2 (shift_upper hn')⟩

end CliquePSD
