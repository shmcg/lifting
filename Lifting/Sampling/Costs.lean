import Lifting.Sampling.Log
import Lifting.Sampling.Simulation
import Lifting.Sampling.Normalize

/-!
# Exact complexity measures

Taking the minimum of the positive integer 2^d m and then its base-two
logarithm avoids rounding the support cost. Each minimum is attained
for a probability law and a nonnegative error tolerance.
-/
noncomputable section
namespace Arbitrary.Sampling
open Finset
open Balanced (Word)
open Balanced.Swap (Masks)
open Arbitrary.Sparse
variable {X Y : Type} [Fintype X] [Fintype Y] {n d m q : ℕ}
    {p : Word n → ℝ} {ε : ℝ}

def score (d m : ℕ) : ℝ := (d:ℝ) + lg m

/-- A common support or one support per root, using Walsh coefficients. -/
inductive Scope | joint | individual

def fits (s : Scope) (d m : ℕ) (h : Word n → ℝ) : Prop :=
  match s with
  | .joint => JointSOS (d+1) m h
  | .individual => SparseSOS (d+1) m h

lemma forget_joint {h : Word n → ℝ} (hh : JointSOS d m h) : SparseSOS d m h := by
  obtain ⟨U,J,_,r,hu,hd,hs,he⟩ := hh
  rw [funext he]
  exact SparseSOS.sum univ (p := fun i z => (r i z)^2)
    (fun i => .square (hd i) ⟨U,hu,hs i⟩)

variable (G : Gadget X Y)

def Witness (s : Scope) (p : Word n → ℝ) (ε : ℝ) (d m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ h, fits s d m h ∧ (∑ z, base G z * h z) = 1 ∧
    tv p (fun z => base G z * h z) ≤ ε

def prices (s : Scope) (p : Word n → ℝ) (ε : ℝ) : Set ℕ :=
  {a | ∃ d m, Witness G s p ε d m ∧ a = 2^d * m}

def cost (s : Scope) (p : Word n → ℝ) (ε : ℝ) : ℝ :=
  lg (sInf (prices G s p ε) : ℕ)

abbrev U (p : Word n → ℝ) (ε : ℝ) := cost G .joint p ε
abbrev S (p : Word n → ℝ) (ε : ℝ) := cost G .individual p ε

lemma Witness.individual (h : Witness G .joint p ε d m) : Witness G .individual p ε d m := by
  obtain ⟨hm,f,hf,h1,he⟩ := h
  exact ⟨hm,f,forget_joint hf,h1,he⟩

lemma full_witness (hp : Law p) (hε : 0 ≤ ε) :
    Witness G .joint p ε n (Fintype.card (Masks n)) := by
  obtain ⟨h,hs,he⟩ := joint_all G hp
  refine ⟨Fintype.card_pos,h,hs,?_,?_⟩
  · simp only [he,hp.2]
  · simpa only [tv,he,min_self,hp.2, sub_self] using hε

lemma prices_nonempty (s : Scope) (hp : Law p) (hε : 0 ≤ ε) :
    (prices G s p ε).Nonempty := by
  have h := full_witness G hp hε
  cases s with
  | joint => exact ⟨_,n,_,h,rfl⟩
  | individual => exact ⟨_,n,_,Witness.individual G h,rfl⟩

lemma log_price (d : ℕ) (hm : 1 ≤ m) : lg ((2^d*m : ℕ) : ℝ) = score d m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  push_cast
  rw [lg_mul (by positivity) hm', lg_pow (by norm_num), lg_two, mul_one, score]

lemma cost_attained (s : Scope) (hp : Law p) (hε : 0 ≤ ε) :
    ∃ d m, Witness G s p ε d m ∧ cost G s p ε = score d m := by
  obtain ⟨d,m,h,he⟩ := Nat.sInf_mem (prices_nonempty G s hp hε)
  exact ⟨d,m,h,by rw [cost,he,log_price _ h.1]⟩

lemma cost_le {s : Scope} (hw : Witness G s p ε d m) : cost G s p ε ≤ score d m := by
  have h : 2^d*m ∈ prices G s p ε := ⟨d,m,hw,rfl⟩
  have hpos : 0 < sInf (prices G s p ε) := by
    obtain ⟨a,b,hw',eq⟩ := Nat.sInf_mem (Set.nonempty_of_mem h)
    rw [eq]
    have hb : 0 < b := hw'.1
    positivity
  rw [cost,← log_price d hw.1]
  exact lg_mono (by positivity) (Nat.cast_le.mpr (Nat.sInf_le h))

theorem S_le_U (hp : Law p) (hε : 0 ≤ ε) : S G p ε ≤ U G p ε := by
  obtain ⟨d,m,h,eq⟩ := cost_attained G .joint hp hε
  exact (cost_le G (Witness.individual G h)).trans_eq eq.symm

section Quantum
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {P : I → J → ℝ}

def QuantumWitness (P : I → J → ℝ) (ε : ℝ) (q : ℕ) : Prop :=
  ∃ R, CanSample q R ∧ tv₂ P R ≤ ε

/-- Minimum total qubits sent by a product-start protocol with no inputs. -/
def Q (P : I → J → ℝ) (ε : ℝ) : ℕ := sInf {q | QuantumWitness P ε q}

lemma Q_le (h : QuantumWitness P ε q) : Q P ε ≤ q := Nat.sInf_le h

lemma Q_attained (hP : Law₂ P) (hε : 0 ≤ ε) : QuantumWitness P ε (Q P ε) := by
  apply Nat.sInf_mem (s := {q | QuantumWitness P ε q})
  let D : Matrix I J ℝ := Matrix.of fun x y => Real.sqrt (P x y)
  have he (x y) : (D x y)^2 = P x y := Real.sq_sqrt (hP.1 x y)
  have ht : (∑ x, ∑ y, D x y ^ 2) = 1 := by simp only [he,hP.2]
  have hm : measure D id id = P := by
    funext x y
    simp [measure,ite_and,he]
  have hr : D.rank ≤ 2^D.rank := (Nat.lt_two_pow_self).le
  refine ⟨_,_,canSample_of_amplitude D id id hr ht,?_⟩
  simpa only [hm,tv₂,min_self,hP.2,sub_self] using hε

end Quantum
end Arbitrary.Sampling
