import PCProof.PCSections

/-!
# Simultaneous success for the two players

The residual probabilistic obligation in the arbitrary-degree simulation
is a *per-request* estimate, with a common law on the coupled draws. This
file proves the union bound, including the constants, and passes the
successful outcome to the syntactic PC derivation.
-/

namespace PCAll
open PCL Finset
open scoped Classical
noncomputable section

variable {s t : ℕ}

/-- The error budget for one requested cover, with one-sided width
`r = 16 * t` and degree budget `D = 8 * r`. -/
def error (t : ℕ) : ℝ :=
  2 * 8^(16*t) * (1 / 2^(6*(16*t)+1) + 2^t / 10^(16*t+1))

theorem budget (hs : 0 < s) (h : 2*s ≤ 2^t) :
    (2 : ℝ) * (3*s + 1) * error t < 1 := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp at h
    omega
  have bound : (2 : ℝ) * (3*s + 1) ≤ 4 * 2^t := by
    exact_mod_cast (show 2*(3*s+1) ≤ 4 * 2^t by omega)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound (by unfold error; positivity)) ?_
  have factors : 4 * 2^t * error t =
      4 * ((2 : ℝ) * 8^16 / (2^6)^16)^t + (4/5) * (4 * 8^16 / (10:ℝ)^16)^t := by
    unfold error
    rw [show (4:ℝ) * 8^16 = (2 * 2) * 8^16 by norm_num]
    simp only [pow_add, pow_one, pow_mul, div_pow, mul_pow]
    ring
  rw [factors]
  have h₁ : ((2 : ℝ) * 8^16 / (2^6)^16)^t ≤ 2 * 8^16 / (2^6)^16 :=
    pow_le_of_le_one (by norm_num) (by norm_num) ht
  have h₂ : ((4 : ℝ) * 8^16 / 10^16)^t ≤ 4 * 8^16 / 10^16 :=
    pow_le_of_le_one (by norm_num) (by norm_num) ht
  linarith

/-- No independence of the two sides or of individual requests is needed. -/
theorem simultaneous {Ω J : Type} [Fintype Ω] [Fintype J]
    (weight : Ω → ℝ) (good : Ω → J → Prop)
    (hw : ∀ o, 0 ≤ weight o) (hn : ∑ o, weight o = 1)
    (ε : ℝ) (hε : Fintype.card J * ε < 1)
    (h : ∀ j, ∑ o, (if good o j then (0 : ℝ) else weight o) ≤ ε) :
    ∃ o, ∀ j, good o j := by
  by_contra! bad
  let cost := fun o j => if good o j then (0 : ℝ) else weight o
  have hcost : ∀ o, weight o ≤ ∑ j, cost o j := by
    intro o
    obtain ⟨j,hj⟩ := bad o
    have h₀ : ∀ i ∈ (univ : Finset J), 0 ≤ cost o i := by
      intro i _
      unfold cost
      split <;> simp [hw]
    have e : cost o j = weight o := if_neg hj
    exact e.symm.le.trans (single_le_sum h₀ (mem_univ j))
  have hh : 1 ≤ (Fintype.card J : ℝ) * ε := by
    calc
      1 = ∑ o, weight o := hn.symm
      _ ≤ ∑ o, ∑ j, cost o j := sum_le_sum (fun o _ => hcost o)
      _ = ∑ j, ∑ o, cost o j := sum_comm
      _ ≤ ∑ _ : J, ε := sum_le_sum (fun j _ => h j)
      _ = _ := by simp
  exact hε.not_ge hh

variable {I Q Z A : Type} [Fintype I] [DecidableEq I] [DecidableEq Q]
  {R : (I → Bool) → Z → Prop} {K : Type} [Field K] {r D : ℕ}

/-- One request for the root, and three per node. Inapplicable requests
succeed vacuously. -/
abbrev Request (s : ℕ) := Option (Fin s × Fin 3)

def check (K : Type) [Field K] (D : ℕ) {B : Fin s → Set (Table I Q)}
    (L : Lists B r) (root : Fin s) (u w : Fin s → Fin s)
    (owns : I → Prop) (a : I → Q) (j : Request s) : Prop :=
  let terms := L.logical owns a
  match j with
  | none => (1 : (I → Bool) → K) ∈ spanTerms K D (terms root)
  | some (v,k) => u v < v →
      if k = 0 then B v ⊆ B (u v) → ∀ p ∈ terms v, ind K p ∈ spanTerms K D (terms (u v))
      else if k = 1 then B v ⊆ B (w v) → ∀ p ∈ terms v, ind K p ∈ spanTerms K D (terms (w v))
      else B v ⊆ B (u v) ∪ B (w v) →
        ∀ p ∈ terms v, ind K p ∈ spanTerms K D (terms (u v) ∪ terms (w v))

private theorem all_checks {B : Fin s → Set (Table I Q)}
    {L : Lists B r} {root : Fin s} {u w : Fin s → Fin s}
    {owns : I → Prop} {a : I → Q}
    (hm : ∀ i, owns i → (i,a i) ∈ L.mask)
    (h : ∀ j, check K D L root u w owns a j) :
    Success K D L root u w owns a := by
  refine ⟨hm, ?_, h none⟩
  intro v hv
  constructor
  · simpa [check,hv] using h (some (v,0))
  · simpa [check,hv] using h (some (v,1))
  · simpa [check,hv] using h (some (v,2))

/-- The two masks are coupled through their disjoint selected rows. -/
structure Sample (P : Index A R s) (e : Letter Q ≃ A) (r : ℕ) where
  d : Draw I Q
  left : Lists (restrictIndex P e d).A r
  right : Lists (restrictIndex P e d).B r
  usedLeft : ∀ i, d.owner i = true → (i,d.addressB i) ∈ left.mask
  usedRight : ∀ i, d.owner i = false → (i,d.addressA i) ∈ right.mask

variable {P : Index A R s} {e : Letter Q ≃ A}

def Sample.good (K : Type) [Field K] (D : ℕ)
    (E : Edges P) (x : Sample P e r) (j : Bool × Request s) : Prop :=
  if j.1 then
    check K D x.left P.root E.first E.second (fun i => x.d.owner i = true) x.d.addressB j.2
  else
    check K D x.right P.root E.first E.second (fun i => x.d.owner i = false) x.d.addressA j.2

theorem Sample.witnesses (E : Edges P) (x : Sample P e r)
    (h : ∀ j, Sample.good K D E x j) :
    Witnesses K P E e r D := by
  refine ⟨x.d,⟨x.left,all_checks x.usedLeft ?_⟩,⟨x.right,all_checks x.usedRight ?_⟩⟩
  · exact fun j => h (true,j)
  · exact fun j => h (false,j)

/-- Natural ceiling logarithm including the factor two in Theorem 1. -/
def logSize (s : ℕ) := Nat.clog 2 (2 * s)

/-- The outstanding per-request estimate can be established by choosing
a distribution on a finite space of coupled samples. This statement
imposes no prior bound on the number of variables. -/
structure PerRequest (K : Type) [Field K] (P : Index A R s)
    (E : Edges P) (e : Letter Q ≃ A) where
  Ω : Type
  [finite : Fintype Ω]
  weight : Ω → ℝ
  nonneg : ∀ o, 0 ≤ weight o
  normalized : ∑ o, weight o = 1
  sample : Ω → Sample P e (16 * logSize s)
  estimate : ∀ j : Bool × Request s, (∑ o,
    if Sample.good K (8 * (16 * logSize s)) E (sample o) j then (0 : ℝ) else weight o)
    ≤ error (logSize s)

theorem per_request_witnesses (E : Edges P) (H : PerRequest K P E e) :
    Witnesses K P E e (16 * logSize s) (8 * (16 * logSize s)) := by
  letI : Fintype H.Ω := H.finite
  have hcard : (Fintype.card (Bool × Request s) : ℝ) * error (logSize s) < 1 := by
    have hs : 0 < s := Nat.zero_le P.root.val |>.trans_lt P.root.isLt
    have hb := budget (t := logSize s) hs (Nat.le_pow_clog (by decide : 1 < 2) (2 * s))
    simpa [Request,Fintype.card_prod,Fintype.card_option,mul_comm] using hb
  obtain ⟨o,ho⟩ := simultaneous H.weight
    (fun o => Sample.good K (8 * (16 * logSize s)) E (H.sample o))
    H.nonneg H.normalized _ hcard H.estimate
  exact Sample.witnesses E (H.sample o) ho

/-- The deterministic and union-bound parts of Theorem 1. The hypothesis
is one common law with a marginal estimate for each of the 6s+2 requests. -/
theorem pc_of_per_request (m : ℕ) (P : Index (Fin (2 * m * 2^m)) R s)
    (E : Edges P) (H : PerRequest K P E (encoding m)) :
    PolynomialCalculus K R (256 * logSize s) 1 :=
  simulate m _ P E (per_request_witnesses E H)

end
end PCAll
