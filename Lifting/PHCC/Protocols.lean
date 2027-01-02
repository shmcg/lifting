module

public import Lifting.PHCC.Central

@[expose] public section

/-!
# Second-level communication predicates

A witness chooses one family of forbidden rectangles. It succeeds when
the input pair belongs to none of the rectangles in that family.
-/

namespace PHCC
open Filter

def Sigma2At {X Y : Type} (b : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V)
    (A : U → V → X → Bool) (B : U → V → Y → Bool),
    Fintype.card U ≤ 2^b ∧ Fintype.card V ≤ 2^b ∧
      ∀ x y, f x y = true ↔ ∃ a, ∀ v, ¬ (A a v x = true ∧ B a v y = true)

def Sigma2cc : Set Language := {L |
  ∃ b : ℕ → ℕ, PL b ∧ ∀ᶠ n in atTop, Sigma2At (b n) (L n)}

def Pi2cc : Set Language := {L | (fun n x y => !(L n x y)) ∈ Sigma2cc}

variable {X Y : Type} {b b' : ℕ} {f : X → Y → Bool}

theorem Sigma2At.widen (h : Sigma2At b f) (h' : b ≤ b') : Sigma2At b' f := by
  obtain ⟨U, V, u, v, A, B, hU, hV, hf⟩ := h
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) h'
  exact ⟨U, V, u, v, A, B, hU.trans hpow, hV.trans hpow, hf⟩

/-- One negation on each rectangle, an AND, and an OR implemented by De Morgan. -/
theorem Sigma2At.to_rc (h : Sigma2At b f) : RC 0 (2^b) 5 f := by
  obtain ⟨U, V, u, v, A, B, hU, hV, hf⟩ := h
  let G (a : U) (w : V) (x : X) (y : Y) := !(A a w x && B a w y)
  have hg (a : U) (w : V) : RC 0 (2^b) 1 (G a w) :=
    RC.neg (RC.rect 0 (A a w) (B a w))
  have hc := Upper.anyOf hU (fun a x y => decide (∀ w, G a w x y = true))
    (fun a => RC.conj hV (G a) (hg a))
  convert hc using 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [hf, decide_eq_true_eq, G]
  refine exists_congr fun a => forall_congr' fun w => ?_
  cases A a w x <;> cases B a w y <;> simp

theorem sigma2_subset_ph : Sigma2cc ⊆ PHcc := by
  rintro L ⟨c, hc, h⟩
  refine ⟨5, c, hc, ?_⟩
  filter_upwards [h] with n hn
  exact hn.to_rc

theorem pi2_subset_ph : Pi2cc ⊆ PHcc := by
  intro L h
  obtain ⟨d, c, hc, hh⟩ := sigma2_subset_ph (show (fun n x y => !(L n x y)) ∈ Sigma2cc from h)
  refine ⟨d+1, c, hc, ?_⟩
  filter_upwards [hh] with n hn
  simpa using RC.neg hn

/-- For each pair of quantified messages, deterministic verifier transcripts
form a partition into rectangles. Each rectangle has a fixed output bit.
The three parameters bound the message lengths and the transcript length. -/
def PartitionVerifierAt {X Y : Type} (u v t : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (U V T : Type) (_ : Fintype U) (_ : Fintype V) (_ : Fintype T)
      (A : U → V → T → X → Bool) (B : U → V → T → Y → Bool)
      (out : U → V → T → Bool),
    Fintype.card U ≤ 2^u ∧ Fintype.card V ≤ 2^v ∧ Fintype.card T ≤ 2^t ∧
    (∀ a w x y, ∃! i, A a w i x = true ∧ B a w i y = true) ∧
    ∀ x y, f x y = true ↔ ∃ a, ∀ w, ∃ i,
      A a w i x = true ∧ B a w i y = true ∧ out a w i = true

/-- The universal message may name a rejecting transcript. Accepting
transcripts are replaced by empty rectangles. -/
theorem PartitionVerifierAt.to_sigma2 {u v t : ℕ} (h : PartitionVerifierAt u v t f) :
    Sigma2At (max u (v+t)) f := by
  obtain ⟨U, V, T, hU, hV, hT, A, B, out, hu, hv, ht, hpart, hf⟩ := h
  let F (a : U) (wi : V × T) (x : X) := A a wi.1 wi.2 x && !(out a wi.1 wi.2)
  let G (a : U) (wi : V × T) (y : Y) := B a wi.1 wi.2 y
  refine ⟨U, V × T, hU, inferInstance, F, G,
    hu.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)), ?_, ?_⟩
  · rw [Fintype.card_prod]
    refine (Nat.mul_le_mul hv ht).trans ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  · intro x y
    rw [hf]
    refine exists_congr fun a => ?_
    constructor
    · rintro hacc ⟨w,i⟩ ⟨hi,hj⟩
      obtain ⟨j, hA, hB, hout⟩ := hacc w
      have ha : A a w i x = true := by
        simp only [F, Bool.and_eq_true] at hi
        exact hi.1
      have he : i = j := (hpart a w x y).unique ⟨ha, hj⟩ ⟨hA, hB⟩
      subst i
      simp [F, hout] at hi
    · intro hs w
      obtain ⟨i, ⟨hi,hj⟩, _⟩ := hpart a w x y
      refine ⟨i, hi, hj, ?_⟩
      cases ho : out a w i with
      | true => rfl
      | false => exact (hs (w,i) ⟨by simp [F,hi,ho], hj⟩).elim

/-- In the opposite direction the two players reveal their local
membership bits. The four possible transcripts form a partition. -/
theorem Sigma2At.to_partition (h : Sigma2At b f) : PartitionVerifierAt b b 2 f := by
  obtain ⟨U, V, hU, hV, A, B, hu, hv, hf⟩ := h
  let F (a : U) (w : V) (i : Bool × Bool) (x : X) := decide (i.1 = A a w x)
  let G (a : U) (w : V) (i : Bool × Bool) (y : Y) := decide (i.2 = B a w y)
  let out (_ : U) (_ : V) (i : Bool × Bool) := !(i.1 && i.2)
  refine ⟨U, V, Bool × Bool, hU, hV, inferInstance, F, G, out, hu, hv,
    by simp, ?_, ?_⟩
  · intro a w x y
    refine ⟨(A a w x, B a w y), by simp [F,G], ?_⟩
    rintro ⟨i,j⟩ hij
    simpa [F,G] using hij
  · intro x y
    rw [hf]
    refine exists_congr fun a => forall_congr' fun w => ?_
    simp only [Prod.exists, F, G, out, decide_eq_true_eq]
    cases A a w x <;> cases B a w y <;> simp

/-- Polylogarithmic bounds absorb the extra transcript bits. -/
theorem sigma2_iff_partition (L : Language) :
    L ∈ Sigma2cc ↔ ∃ u v t : ℕ → ℕ, PL u ∧ PL v ∧ PL t ∧
      ∀ᶠ n in atTop, PartitionVerifierAt (u n) (v n) (t n) (L n) := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c,c,_,hc,hc,PL.const 2,?_⟩
    filter_upwards [h] with n hn
    exact hn.to_partition
  · rintro ⟨u,v,t,hu,hv,ht,h⟩
    refine ⟨_, hu.add (hv.add ht), ?_⟩
    filter_upwards [h] with n hn
    exact hn.to_sigma2.widen (by omega)

end PHCC

/-!
# A nonadaptive batch of nondeterministic communication queries

A bit is the answer to one fixed list of at most 2^b rectangles. All
queries are fixed before the inputs are seen. The final Boolean decoder
is arbitrary and sees only the answer vector. The two second-level
protocols below do not use the geometric hypotheses.
-/
namespace PHCC
open Filter

/-- The two budgets count queries and bits per witness, respectively. -/
def BatchNPAt {X Y : Type} (q b : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (I W : Type) (_ : Fintype I) (_ : Fintype W)
    (A : I → W → X → Bool) (B : I → W → Y → Bool)
    (ans : X → Y → I → Bool) (D : (I → Bool) → Bool),
    Fintype.card I ≤ q ∧ Fintype.card W ≤ 2^b ∧
    (∀ x y i, ans x y i = true ↔ ∃ w, A i w x = true ∧ B i w y = true) ∧
    (∀ x y, D (ans x y) = f x y)

/-- An arbitrary Boolean function of polylogarithmically many nonadaptive
NP communication tests, each with polylogarithmic witness length. -/
def ParallelNPcc : Set Language :=
  {L | ∃ q b : ℕ → ℕ, PL q ∧ PL b ∧ ∀ᶠ n in atTop, BatchNPAt (q n) (b n) (L n)}

namespace BatchNPAt
variable {q b : ℕ} {X Y : Type} {f : X → Y → Bool}

theorem complement (h : BatchNPAt q b f) : BatchNPAt q b (fun x y => !(f x y)) := by
  obtain ⟨I,W,hI,hW,A,B,ans,D,hq,hb,ha,hd⟩ := h
  exact ⟨I,W,hI,hW,A,B,ans,fun z => !(D z),hq,hb,ha,
    fun x y => congrArg Bool.not (hd x y)⟩

/-- A single existential message records a witness for each yes and
a blank for each no. A universal message checks either player's local
consistency, or challenges one no by supplying a query and a witness. -/
theorem sigma2 (h : BatchNPAt q b f) : Sigma2At ((q+1)*(b+1)) f := by
  classical
  obtain ⟨I,W,hI,hW,A,B,ans,D,hq,hb,ha,hd⟩ := h
  let U := I → Option W
  let V := Bool ⊕ (I × W)
  let claim (u : U) := fun i => (u i).isSome
  let left (u : U) (x : X) : Prop :=
    D (claim u) = true ∧ ∀ i w, u i = some w → A i w x = true
  let right (u : U) (y : Y) : Prop :=
    ∀ i w, u i = some w → B i w y = true
  let rejectA (u : U) (v : V) (x : X) : Bool :=
    match v with
    | .inl true => decide (¬ left u x)
    | .inl false => true
    | .inr (i,w) => decide (u i = none) && A i w x
  let rejectB (u : U) (v : V) (y : Y) : Bool :=
    match v with
    | .inl true => true
    | .inl false => decide (¬ right u y)
    | .inr (i,w) => B i w y
  have ok (u : U) (x : X) (y : Y) :
      (∀ v, ¬ (rejectA u v x = true ∧ rejectB u v y = true)) ↔
      left u x ∧ right u y ∧ ∀ i, u i = none → ans x y i ≠ true := by
    constructor
    · intro hv
      refine ⟨by simpa [rejectA,rejectB] using hv (.inl true),
        by simpa [rejectA,rejectB] using hv (.inl false), ?_⟩
      intro i hi ht
      obtain ⟨w,hl,hr⟩ := (ha x y i).mp ht
      exact hv (.inr (i,w)) ⟨by simp [rejectA,hi,hl],hr⟩
    · rintro ⟨hl,hr,hn⟩ (z|⟨i,w⟩)
      · cases z <;> simp [rejectA,rejectB,hl,hr]
      · intro hz
        have hpair : u i = none ∧ A i w x = true := by simpa [rejectA] using hz.1
        exact hn i hpair.1 ((ha x y i).mpr ⟨w,hpair.2,hz.2⟩)
  refine ⟨U,V,inferInstance,inferInstance,rejectA,rejectB,?_,?_,?_⟩
  · simp only [U,Fintype.card_fun,Fintype.card_option]
    rw [Nat.mul_comm (q+1),Nat.pow_mul]
    have h1 : Fintype.card W + 1 ≤ 2^(b+1) := by
      have hp : 0 < 2^b := by positivity
      rw [pow_succ]; omega
    exact (Nat.pow_le_pow_left h1 _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  · simp only [V,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod]
    have hp : 1 ≤ 2^b := by exact Nat.one_le_pow b 2 (by decide)
    calc
      2 + Fintype.card I * Fintype.card W ≤ 2 + q * 2^b :=
        Nat.add_le_add_left (Nat.mul_le_mul hq hb) _
      _ ≤ (q + 2) * 2^b := by rw [Nat.add_mul]; omega
      _ ≤ 2^(q+1) * 2^b := by
        apply Nat.mul_le_mul_right
        exact Nat.lt_two_pow_self
      _ ≤ 2^((q+1)*(b+1)) := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; nlinarith)
  · intro x y
    constructor
    · intro hf
      have witness (i : I) : ∃ z : Option W,
          z.isSome = ans x y i ∧ ∀ w, z = some w → A i w x = true ∧ B i w y = true := by
        cases hv : ans x y i with
        | false => exact ⟨none,rfl,by simp⟩
        | true =>
          obtain ⟨w,hl,hr⟩ := (ha x y i).mp hv
          exact ⟨some w,rfl,by simpa using And.intro hl hr⟩
      choose u hu hw using witness
      have heq : claim u = ans x y := funext hu
      refine ⟨u,(ok u x y).mpr ⟨⟨by rw [heq,hd,hf],fun i w hi => (hw i w hi).1⟩,
        fun i w hi => (hw i w hi).2,?_⟩⟩
      intro i hi
      rw [← hu i,hi]; exact (by decide : false ≠ true)
    · rintro ⟨u,hv⟩
      obtain ⟨⟨hout,hl⟩,hr,hn⟩ := (ok u x y).mp hv
      have heq : claim u = ans x y := by
        funext i
        cases hi : u i with
        | none => simp [claim,hi,Bool.eq_false_iff.mpr (hn i hi)]
        | some w =>
          have hyes := (ha x y i).mpr ⟨w,hl i w hi,hr i w hi⟩
          simp [claim,hi,hyes]
      rw [← hd,← heq]; exact hout
end BatchNPAt

theorem parallel_subset_second : ParallelNPcc ⊆ Sigma2cc ∩ Pi2cc := by
  rintro L ⟨q,b,hq,hb,hc⟩
  have hcost := (hq.add (PL.const 1)).mul (hb.add (PL.const 1))
  exact ⟨⟨_,hcost,hc.mono fun _ hn => hn.sigma2⟩,
      ⟨_,hcost,hc.mono fun _ hn => hn.complement.sigma2⟩⟩

end PHCC
