import Lifting.Revision.CliqueLift
import Lifting.Revision.CliqueBounds
import Lifting.Revision.RootSize
import Lifting.Revision.RootFourier
import Lifting.Revision.RootSample

/-!
# Full one-sided PSD rank curve (Corollary 8.7)

Construct a single sparse real square on *all* sign words, then lift it
to the matrix of all clique choices against all cuts. Both constants in
the final comparison are independent of n and η.
-/
noncomputable section
namespace CliquePSD
open Real Balanced

theorem near_mid : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ η : ℝ, 1/(n:ℝ)^2 ≤ η → η ≤ 1/4096 → ∃ r : ℕ, NearOrder n η r ∧
      log (1+(r:ℝ)) ≤ K * (log n + n * √η) := by
  refine ⟨2000,by norm_num,?_⟩
  intro n ho hn η he he'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have hη := le_trans (by positivity : 0 ≤ 1/(n:ℝ)^2) he
  have ht : 1 ≤ (n:ℝ)*√η := by
    have h : 1 ≤ ((n:ℝ)*√η)^2 := by
      rw [mul_pow,sq_sqrt hη,mul_comm]
      exact (div_le_iff₀ (by positivity)).mp he
    nlinarith [show 0 ≤ (n:ℝ)*√η by positivity]
  obtain ⟨k,hk,hu⟩ := dyadic_length ht
  have hδ : 0 < accuracy n := by unfold accuracy; positivity
  have hδ' : accuracy n ≤ 1 := by
    unfold accuracy
    exact div_le_self zero_le_one (by nlinarith [one_le_pow₀ hn1 (n:=3)])
  obtain ⟨hs,hm⟩ := root_budget hn (k+1)
  obtain ⟨m,hsize,s,a,hd,hclose⟩ := sample_root
    (le_trans hn1 (le_add_of_nonneg_right (by positivity : 0 ≤ (16:ℝ)^(2^(k+1) : ℕ))))
    hδ hδ' _ hs hm
  obtain ⟨r,hr,hsmall⟩ := lift_approx ho s a hd (fun z => root_robust ho hn he he' hk z (hclose z))
  refine ⟨r,hr,root_size hn ht ?_ hsize hsmall⟩
  push_cast
  rw [pow_succ]
  linarith

/-- Corollary 8.7, with uniform quantifiers, including both endpoints. -/
theorem rankUp_curve :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ n : ℕ, Odd n → 3 ≤ n → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      b * (log n + n * √η) ≤ log (1+(rankUp n η:ℝ)) ∧
      log (1+(rankUp n η:ℝ)) ≤ B * (log n + n * √η) :=
  rankUp_curve_of_mid near_mid

end CliquePSD
