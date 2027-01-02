import Lifting.Quantum.Complex
/-! Sampling and decision lifting for complex two-way protocols. -/
noncomputable section
namespace Quantum
open Balanced
variable {n r s q : ℕ}

/-- Fixed message schedule, q qubits, Schmidt support at most 2^s.
The accuracy is 2^(-l) in total variation on every fiber. -/
theorem complex_sampling :
    ∃ L : ℕ, 0 < L ∧ ∀ {n s r q l : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
      [Nonempty Z] (P : Answers n Z), Comm.Protocol s r q P →
      Samples (r * (L * (s+q+l+2))) (law P) (eps l) := by
  obtain ⟨L,hL,h⟩ := two_way
  refine ⟨L,hL,?_⟩
  intro n s r q l Z _ _ _ P hp
  rw [show s+q+l+2=s+1+q+l+1 by omega]
  exact h P hp.real

theorem complex_lifting :
    ∃ L : ℕ, 0 < L ∧ ∀ {n s r q : ℕ} (P : Answers n Bool)
      (f : Word n → Bool) (S : Set (Word n)), Comm.Protocol s r q P →
      Solves f S (2/3) P → Decides f S (3/5) (r * (L * (s+q+6))) := by
  obtain ⟨L,hL,h⟩ := lifting
  refine ⟨L,hL,?_⟩
  intro n s r q P f S hp hf
  rw [show s+q+6=s+1+q+5 by omega]
  exact h P f S hp.real hf

/-- A query lower bound is stated by excluding every circuit below m. -/
def Hard (f : Word n → Bool) (S : Set (Word n)) (m : ℕ) :=
  ∀ Q, Decides f S (3/5) Q → m ≤ Q

theorem lower_bound :
    ∃ C : ℕ, 0 < C ∧ ∀ {n s r q m : ℕ} (P : Answers n Bool)
      (f : Word n → Bool) (S : Set (Word n)), Comm.Protocol s r q P →
      Solves f S (2/3) P → Hard f S m →
      m ≤ C * r * (s+q+1) ∧ m ≤ C * q * (s+q+1) := by
  obtain ⟨L,hL,h⟩ := complex_lifting
  refine ⟨6*L,by omega,?_⟩
  intro n s r q m P f S hp hf hh
  have hm := hh _ (h _ _ _ hp hf)
  have hr := count hp.real
  have he : m ≤ 6*L*r*(s+q+1) := by
    apply hm.trans
    rw [show 6*L*r*(s+q+1)=r*(L*(6*(s+q+1))) by ring]
    gcongr; omega
  exact ⟨he,he.trans (by gcongr)⟩

/-- No initial entanglement. Includes partial functions, with no round restriction. -/
theorem unassisted :
    ∃ C : ℕ, 0 < C ∧ ∀ {n r q m : ℕ} (P : Answers n Bool)
      (f : Word n → Bool) (S : Set (Word n)), Comm.Protocol 0 r q P →
      Solves f S (2/3) P → Hard f S m → m ≤ C*q^2 := by
  obtain ⟨C,hC,h⟩ := lower_bound
  refine ⟨2*C,by omega,?_⟩
  intro n r q m P f S hp hf hh
  have ht := (h P f S hp hf hh).2
  cases q with
  | zero => simpa using ht
  | succ q =>
    apply ht.trans
    rw [show 2*C*(q+1)^2 = C*(q+1)*(2*(q+1)) by ring]
    gcongr; omega
end Quantum
