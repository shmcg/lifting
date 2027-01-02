import Lifting.Analytic.Simulate

/-! Information and query costs on one specified fiber. The promise and
the correctness test are independent of the reference input. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Arbitrary Real Finset
open scoped BigOperators Classical
variable {n k : ℕ} {X Y A : Type} [Fintype X] [Fintype Y]
    {G : Gadget X Y} {z : Word n}

structure Search (n : ℕ) (A : Type) where
  domain : Set (Word n)
  valid : Word n → Finset A
  total : ∀ w ∈ domain, (valid w).Nonempty

def queryCosts (R : Search n A) (ε : ℝ) (z : Word n) : Set ℝ :=
  {q | ∃ F, Reads z A F q ∧ ∀ w ∈ R.domain, 1-ε ≤ ∑ a ∈ R.valid w, F w a}

def infoCosts (G : Gadget X Y) (R : Search n A) (ε : ℝ) (z : Word n) : Set ℝ :=
  {c | ∃ P, Runs G z A (fun _ _ => 1) P (c * log 2) ∧
    ∀ x y, out G x y ∈ R.domain → 1-ε ≤ ∑ a ∈ R.valid (out G x y), P a x y}

def Q (R : Search n A) (ε : ℝ) (z : Word n) := sInf (queryCosts R ε z)
def IC (G : Gadget X Y) (R : Search n A) (ε : ℝ) (z : Word n) :=
  sInf (infoCosts G R ε z)

variable {R : Search n A} {ε q c γ : ℝ}

lemma query_bdd (R : Search n A) (ε : ℝ) (z : Word n) :
    BddBelow (queryCosts R ε z) := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,h,_⟩
  exact h.nonneg

lemma query_feasible [Fintype A] [Nonempty A] (R : Search n A) (hε : 0 ≤ ε) (z : Word n) :
    (queryCosts R ε z).Nonempty := by
  have ha (w : Word n) : ∃ a, w ∈ R.domain → a ∈ R.valid w := by
    by_cases h : w ∈ R.domain
    · obtain ⟨a,ha⟩ := R.total w h
      exact ⟨a,fun _ => ha⟩
    · exact ⟨Classical.arbitrary A,fun h' => (h h').elim⟩
  choose a h using ha
  refine ⟨_,fun w => atom (a w),Reads.full z _ (by intros; unfold atom; split <;> norm_num)
    (by intro; simp [atom]),?_⟩
  intro w hw
  simpa [atom,h w hw] using (sub_le_self (1:ℝ) hε)

theorem query_to_protocol [Regular G] (hb : Computes X Y G.g k)
    (hq : q ∈ queryCosts R ε z) :
    ∃ c ∈ infoCosts G R ε z, c ≤ k * q := by
  obtain ⟨F,hf,he⟩ := hq
  obtain ⟨c,hc,hle⟩ := hf.simulate hb (fun _ _ => 1) (fun _ _ => zero_le_one)
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨c / log 2,⟨_,?_,fun x y h => he _ h⟩,?_⟩
  · rw [div_mul_cancel₀ _ hl.ne']; exact hc
  · rw [div_le_iff₀ hl]
    rw [internal_one,profile_one] at hle
    linarith

theorem protocol_to_query [Fintype A] (hw : HasMeanWidth G γ)
    (hc : c ∈ infoCosts G R ε z) :
    ∃ q ∈ queryCosts R ε z, 2 * (log γ / log 2) * q ≤ c := by
  obtain ⟨P,hp,he⟩ := hc
  obtain ⟨q,hq,ht⟩ := transcript_sampler hp hw
  refine ⟨q,⟨_,hq,?_⟩,?_⟩
  · intro w hw'
    simp only [profile_eq_fiber,← expect_sum_comm]
    refine le_expect (fiber_nonempty G w) fun p h => ?_
    have e : out G p.1 p.2 = w := funext (mem_filter.mp h).2
    simpa only [e] using he p.1 p.2 (e.symm ▸ hw')
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (log_pos (by norm_num))]
    exact ht

theorem costs [Fintype A] [Nonempty A] [Regular G] (hw : HasMeanWidth G γ)
    (hg : 1 < γ) (hb : Computes X Y G.g k)
    (R : Search n A) (hε : 0 ≤ ε) (z : Word n) :
    2 * (log γ / log 2) * Q R ε z ≤ IC G R ε z ∧ IC G R ε z ≤ k * Q R ε z := by
  have hq := query_feasible R hε z
  have hi : (infoCosts G R ε z).Nonempty := by
    obtain ⟨q,hq'⟩ := hq
    obtain ⟨c,hc,_⟩ := query_to_protocol hb hq'
    exact ⟨c,hc⟩
  have hh : 0 ≤ 2 * (log γ / log 2) :=
    mul_nonneg (by norm_num) (div_nonneg (log_pos hg).le (log_pos (by norm_num)).le)
  have lb (c : ℝ) (hc : c ∈ infoCosts G R ε z) :
      2 * (log γ / log 2) * Q R ε z ≤ c := by
    obtain ⟨q,hq',hq''⟩ := protocol_to_query hw hc
    exact (mul_le_mul_of_nonneg_left (csInf_le (query_bdd R ε z) hq') hh).trans hq''
  have bd : BddBelow (infoCosts G R ε z) := ⟨_,fun {c} h => lb c h⟩
  refine ⟨le_csInf hi lb,?_⟩
  have ub (q : ℝ) (h : q ∈ queryCosts R ε z) : IC G R ε z ≤ k * q := by
    obtain ⟨c,hc,hc'⟩ := query_to_protocol hb h
    exact (csInf_le bd hc).trans hc'
  by_cases hk : k = 0
  · obtain ⟨q,h⟩ := hq
    simpa [hk] using ub q h
  · have hp : 0 < (k:ℝ) := by positivity
    rw [← div_le_iff₀' hp]
    exact le_csInf hq fun q h => (div_le_iff₀' hp).mpr (ub q h)

end Pointwise
