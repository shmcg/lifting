module

public import Lifting.PHCC.ProbRank

@[expose] public section

/-!
# Saving one power of the logarithm at the output gate

The final test only needs the requested output accuracy. The stronger
accuracy used for every child therefore contributes at most d-1 powers of
the logarithm to the degree. SignedQC counts only AND and MOD gates, with
OR obtainable by De Morgan's law and with negations on wires free.
-/

namespace PHCC

/-- Ordinary circuits on a list of bottom tests, with free wire negations.
One bit per test suffices even if that test is used at multiple gates. -/
inductive SignedQC {n : ℕ} (p W : ℕ) : ℕ → (Bits n → Bool) → Prop
  | input (d : ℕ) (i : Fin n) : SignedQC p W d (fun x => x i)
  | const (d : ℕ) (b : Bool) : SignedQC p W d (fun _ => b)
  | neg {d : ℕ} {f : Bits n → Bool} :
      SignedQC p W d f → SignedQC p W d (fun x => !(f x))
  | conj {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W)
      (f : ι → Bits n → Bool) (hs : ∀ i, SignedQC p W d (f i)) :
      SignedQC p W (d+1) (fun x => decide (∀ i, f i x = true))
  | modp {d : ℕ} {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ W) (hp : p ≠ 0)
      (f : ι → Bits n → Bool) (hs : ∀ i, SignedQC p W d (f i)) :
      SignedQC p W (d+1) (fun x => decide ((∑ i, (f i x).toNat) % p = 0))
  | pad {d : ℕ} {f : Bits n → Bool} : SignedQC p W d f → SignedQC p W (d+1) f

variable {n p b d W : ℕ}

theorem QC.signed {f : Bits n → Bool} (hf : QC p W d f) : SignedQC p W d f := by
  induction hf with
  | input d i => exact .input d i
  | const d c => exact .const d c
  | neg _ ih => exact .pad (.neg ih)
  | conj h f _ ih => exact .conj h f ih
  | modp h hp f _ ih => exact .modp h hp f ih
  | pad _ ih => exact .pad ih

theorem SignedQC.disj {ι : Type} [Fintype ι] (hw : Fintype.card ι ≤ W)
    (f : ι → Bits n → Bool) (hf : ∀ i, SignedQC p W d (f i)) :
    SignedQC p W (d+1) (fun x => decide (∃ i, f i x = true)) := by
  have h := SignedQC.neg (.conj hw (fun i x => !(f i x)) (fun i => .neg (hf i)))
  convert h using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp

namespace QueryDegree

private def rootCost (p s k : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => ((p-1)*s)^d * (p-1) * (k+1)

private theorem rootCost_le {s k : ℕ} (p d : ℕ) (hs : k+1 ≤ s) :
    rootCost p s k d ≤ ((p-1)*s)^d := by
  cases d with
  | zero => simp [rootCost]
  | succ d =>
    rw [rootCost, Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hs

private theorem rootCost_pos {s : ℕ} (hp : 1 < p) (hs : 0 < s) (k d : ℕ) :
    1 ≤ rootCost p s k d := by
  cases d with
  | zero => exact le_rfl
  | succ d =>
    have h : 0 < p-1 := by omega
    rw [rootCost]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.mul_pos h hs) d) h) (Nat.succ_pos k)

private theorem sim_signed {K : Type} [Field K] [DecidableEq K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (b d k s : ℕ)
    {f : Bits n → Bool} (hf : SignedQC p (2^b) d f) (hs : k + d*(b+1) + 1 ≤ s) :
    ∃ A : Seed s b → Bits n → K,
      (∀ w, Deg (rootCost p s k d) (A w)) ∧
      ∀ z, 2^k * (∑ w, miss (A w z) (f z)) ≤ Fintype.card (Seed s b) := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hspos : 0 < s := by omega
  induction hf generalizing k with
  | input d i =>
    exact ⟨fun _ z => ((z i).toNat : K),
      fun _ => Deg.mono (rootCost_pos hp hspos k d) (Deg.var i), by simp [miss]⟩
  | const d c =>
    exact ⟨fun _ _ => (c.toNat : K),
      fun _ => Deg.mono (Nat.zero_le _) (Deg.const _), by simp [miss]⟩
  | @neg d f _ ih =>
    obtain ⟨A, hr, he⟩ := ih k hs
    refine ⟨fun w z => 1 - A w z, fun w => deg_minus (hr w), ?_⟩
    intro z
    refine (Nat.mul_le_mul_left _ (Finset.sum_le_sum ?_)).trans (he z)
    intro w _
    unfold miss
    by_cases hh : A w z = ((f z).toNat : K)
    · cases h' : f z <;> simp [hh, h']
    · rw [ite_eq_right hh]; split <;> omega
  | @pad d f _ ih =>
    rw [Nat.succ_mul] at hs
    obtain ⟨A, hr, he⟩ := ih k (by omega)
    refine ⟨A, fun w => Deg.mono ((rootCost_le p d (by omega : k+1 ≤ s)).trans ?_) (hr w), he⟩
    rw [rootCost]
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < p-1)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  | @modp d ι _ hw _ f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using fun i => ih i (k+b+1) (by omega)
    obtain ⟨B, hB, eB⟩ := mod_gate p k b _ hw A f hr he
    refine ⟨B, fun w => Deg.mono ?_ (hB w), eB⟩
    rw [rootCost]
    exact (Nat.mul_le_mul_right _ (rootCost_le p d (by omega : k+b+1+1 ≤ s))).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  | @conj d ι _ hw f _ ih =>
    rw [Nat.succ_mul] at hs
    choose A hr he using fun i => ih i (k+b+1) (by omega)
    obtain ⟨t, ht, hbad⟩ := mask_bad (K := K) hw (by omega : k+1 ≤ s)
    obtain ⟨B, hB, eB⟩ := and_gate p k b _ hw A f hr he t ht hbad
    refine ⟨B, fun w => Deg.mono ?_ (hB w), eB⟩
    rw [rootCost]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (rootCost_le p d (by omega : k+b+1+1 ≤ s)))

end QueryDegree

variable [Fact p.Prime]

/-- At fixed error, a depth-d circuit with free negations needs only d−1
powers of the logarithmic fan-in bound for its probabilistic degree. -/
theorem qc_degree_sharp (k : ℕ) (hd : 1 ≤ d) {g : Bits n → Bool}
    (hg : SignedQC p (2^b) d g) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits n → ZMod p),
      (∀ w, Deg (((p-1)*(k+d*(b+1)+1))^(d-1)*(p-1)*(k+1)) (P w)) ∧
      ∀ z, 2^k * (∑ w, if P w z = ((g z).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω := by
  obtain ⟨P, hP, he⟩ := QueryDegree.sim_signed (K := ZMod p) p b d k _ hg le_rfl
  refine ⟨QueryDegree.Seed (k+d*(b+1)+1) b, inferInstance, inferInstance, P, ?_, he⟩
  cases d with
  | zero => omega
  | succ d => exact hP

variable {X Y : Type} [Fintype Y]

/-- Simulation of a signed circuit on n rectangle tests. The bound t controls
the number of distinct tests, and b controls the fan-in. For circuits of
size at most 2^b, one can take t = b. -/
theorem signed_rectangle_rank {t : ℕ} (k : ℕ) (hd : 1 ≤ d) (hn : n ≤ 2^t)
    {g : Bits n → Bool} (hg : SignedQC p (2^b) d g) (A : X → Bits n) (B : Y → Bits n) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
      (∀ w, (P w).rank ≤ 2^((t+1)*(((p-1)*(k+d*(b+1)+1))^(d-1))*(p-1)*(k+1))) ∧
      ∀ x y, 2^k * (∑ w, if P w x y = ((g (fun j => A x j && B y j)).toNat : ZMod p)
        then 0 else 1) ≤ Fintype.card Ω := by
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := qc_degree_sharp k hd hg
  let H (w : Ω) : Matrix (Bits n) (Bits n) (ZMod p) :=
    Matrix.of fun u v => P w (fun j => u j && v j)
  refine ⟨Ω, hΩ, hne, fun w => (H w).submatrix A B, ?_, ?_⟩
  · intro w
    have hr : (H w).rank ≤ (n+1)^(((p-1)*(k+d*(b+1)+1))^(d-1)*(p-1)*(k+1)) :=
      degree_and_rank (RingHom.id (ZMod p)) (hP w)
    refine ((Matrix.rank_submatrix_le (H w) A B).trans hr).trans ?_
    rw [Nat.mul_assoc (t+1) _ (p-1), Nat.mul_assoc (t+1) _ (k+1), Nat.pow_mul 2 (t+1)]
    refine Nat.pow_le_pow_left ?_ _
    rw [Nat.pow_succ]
    have := Nat.one_le_pow t 2 (by decide)
    omega
  · exact fun x y => he (fun j => A x j && B y j)

/-- The earlier fan-in model allows the same bound by unfolding. It counts
a negation as one layer. The signed theorem above also handles free negations. -/
theorem rc_pointwise_sharp (k : ℕ) (hd : 1 ≤ d) {f : X → Y → Bool}
    (hf : RC p (2^b) d f) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Matrix X Y (ZMod p)),
      (∀ w, (P w).rank ≤ 2^((b*d+1)*(((p-1)*(k+d*(b+1)+1))^(d-1))*(p-1)*(k+1))) ∧
      ∀ x y, 2^k * (∑ w, if P w x y = ((f x y).toNat : ZMod p) then 0 else 1)
        ≤ Fintype.card Ω := by
  obtain ⟨A, B, g, hg, hgf⟩ := hf.leaf_variables (Nat.one_le_pow _ _ (by decide))
  obtain ⟨Ω, hΩ, hne, P, hP, he⟩ := signed_rectangle_rank (t := b*d) k hd
    (by rw [Nat.pow_mul]) hg.signed A B
  refine ⟨Ω, hΩ, hne, P, hP, ?_⟩
  intro x y
  have hh := he x y
  rw [hgf] at hh
  exact hh

end PHCC
