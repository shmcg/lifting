import Lifting.Quantum.Interactive
/-! Two-way sampling and lifting, uniformly over all finite prior entanglement. -/
noncomputable section
namespace Quantum
open Balanced Real

/-- Arbitrary finite private memory and prior entanglement. The initial
support dimension does not appear in the simulation cost. -/
def Entangled {n : ℕ} {Z : Type} [Fintype Z] (r q : ℕ) (P : Answers n Z) :=
  ∃ s : ℕ, Comm.Protocol s r q P

lemma sufficient {l : ℕ} {R D u : ℝ} (hd : 1 ≤ D) (hr : R ≤ D) (hu : 0 ≤ u)
    (h : 1024*D^6*(D^2*(D+1)*u) ≤ eps l ^ 2) :
    R*(8*(u*(2*D^2))) ≤ eps l ^ 2/9 := by
  have hD : 0 < D := by linarith
  have h1 : D^3 ≤ D^8 := pow_le_pow_right₀ hd (by decide)
  have h2 : D^3 ≤ D^8*(D+1) :=
    h1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 8*(u*(2*D^2)))).trans
  linarith only [h,mul_le_mul_of_nonneg_right h2 hu,show 0 ≤ D^3*u by positivity]

/-- One algorithm, simultaneously on every fiber and every output event.
l is the number of bits of TV accuracy. -/
theorem entangled_sampling :
    ∃ L : ℕ, 0 < L ∧ ∀ {n r q l : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
      [Nonempty Z] (P : Answers n Z), Entangled r q P →
      Samples (r * (L * (q+l+1))) (law P) (eps l) := by
  obtain ⟨K,k,hK,hk,h⟩ := banks
  obtain ⟨L,hL,hacc⟩ := accuracy hk hK
  refine ⟨L+L,by omega,?_⟩
  intro n r q l Z _ _ _ P hp
  obtain ⟨s,hs⟩ := hp
  let d := L*(q+l+1)
  obtain ⟨δ,M,e,hδ,hM,he,bank',hc⟩ := h n d
  have hu : 0 ≤ K*exp (-k*d) := by positivity
  have hx := hs.real.strong hδ hM he hu bank' hc
  rw [add_mul]
  exact hx.samples (eps_pos _).le (eps_le _)
    (sufficient (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (count hs.real))
      hu (hacc q l))

theorem entangled_lifting :
    ∃ L : ℕ, 0 < L ∧ ∀ {n r q : ℕ} (P : Answers n Bool)
      (f : Word n → Bool) (S : Set (Word n)), Entangled r q P →
      Solves f S (2/3) P → Decides f S (3/5) (r * (L * (q+5))) := by
  obtain ⟨L,hL,h⟩ := entangled_sampling
  refine ⟨L,hL,?_⟩
  intro n r q P f S hp hf
  obtain ⟨I,_,x,y,hx,he⟩ := h (l:=4) P hp
  refine ⟨I,inferInstance,x,y,hx,fun z hz => ?_⟩
  have hl := (abs_le.mp (he z {f z})).1
  norm_num [eps] at hl
  linarith [promised hf z hz]

/-- Round-sensitive and quadratic lifting for promise problems. -/
theorem entangled_lower_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ {n r q m : ℕ} (P : Answers n Bool)
      (f : Word n → Bool) (S : Set (Word n)), Entangled r q P →
      Solves f S (2/3) P → Hard f S m → m ≤ C*r*q ∧ m ≤ C*q^2 := by
  obtain ⟨L,hL,h⟩ := entangled_lifting
  refine ⟨6*L,by omega,?_⟩
  intro n r q m P f S hp hf hh
  have hm := hh _ (h P f S hp hf)
  obtain ⟨_,hp⟩ := hp
  have hr := count hp.real
  have ht : m ≤ 6*L*r*q := by
    by_cases hq : q = 0
    · have : r = 0 := by omega
      simpa [this,hq] using hm
    apply hm.trans
    rw [show 6*L*r*q = r*(L*(6*q)) by ring]
    gcongr; omega
  refine ⟨ht,ht.trans ?_⟩
  rw [sq,← mul_assoc]
  gcongr
end Quantum
