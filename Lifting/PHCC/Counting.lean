module

public import Lifting.PHCC.CarryRank
public import Lifting.PHCC.Sampling

@[expose] public section

/-! Low-rank simultaneous estimators. A single good set works for every
postprocessing of the output. Tensoring the two rank decompositions
permits arbitrary joint decoding with no charge for the output alphabet. -/

namespace PHCC
open scoped Classical

variable {X Y K : Type} [Fintype X] [Fintype Y] [Field K]

def Joint (K : Type) [Field K] (d k : ℕ) (V : X → Y → ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (R : ℕ) (M : I → Matrix X Y K) (v : I → ℕ)
      (G : X × Y → Prop), Fintype.card I * R ≤ 2^d ∧ (∀ i, (M i).rank ≤ R) ∧
    (2^k * (∑ z, if G z then 0 else 1) ≤ Fintype.card (X × Y)) ∧
    ∀ z, G z → ∀ f : ℕ → K, (∑ i, f (v i) * M i z.1 z.2) = f (V z.1 z.2)

variable {V W U : X → Y → ℕ} {d d' k k' : ℕ}

lemma Joint.weaken (h : Joint K d k V) (hd : d ≤ d') (hk : k' ≤ k) :
    Joint K d' k' V := by
  obtain ⟨I,i,R,M,v,G,hc,hr,he,hg⟩ := h
  refine ⟨I,i,R,M,v,G,hc.trans (Nat.pow_le_pow_right (by decide) hd),hr,?_,hg⟩
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)).trans he

lemma Joint.map₂ (h : Joint K d (k+1) V) (h' : Joint K d' (k+1) W)
    (g : ℕ → ℕ → ℕ) : Joint K (d+d') k (fun x y => g (V x y) (W x y)) := by
  obtain ⟨I,i,R,M,v,G,hc,hr,he,hg⟩ := h
  obtain ⟨J,j,S,N,w,H,hc',hr',he',hg'⟩ := h'
  refine ⟨I × J, inferInstance, R*S,
    fun a => Matrix.of fun x y => M a.1 x y * N a.2 x y,
    fun a => g (v a.1) (w a.2), fun z => G z ∧ H z, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, mul_mul_mul_comm, pow_add]
    exact Nat.mul_le_mul hc hc'
  · exact fun a => (rk_pointwise_mul _ _).trans (Nat.mul_le_mul (hr _) (hr' _))
  · have h : (∑ z, @ite ℕ (G z ∧ H z) (Classical.propDecidable _) 0 1) ≤
        (∑ z, if G z then 0 else 1) + ∑ z, if H z then 0 else 1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ => by by_cases a : G z <;> by_cases b : H z <;> simp [a,b]
    apply (Nat.mul_le_mul_left (2^k) h).trans
    rw [Nat.mul_add]
    rw [pow_succ, mul_right_comm] at he he'
    omega
  · intro z hz f
    simp only [Fintype.sum_prod_type, Matrix.of_apply]
    rw [← hg z hz.1 (fun a => f (g a (W z.1 z.2)))]
    apply Finset.sum_congr rfl
    intro a _
    rw [← hg' z hz.2 (fun b => f (g (v a) b)), Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring

lemma Joint.correct {P : X × Y → Prop} [DecidablePred P]
    (h : Joint K d (k+1) V)
    (he : 2^(k+1) * (∑ z, if P z then 0 else 1) ≤ Fintype.card (X × Y))
    (hg : ∀ z : X × Y, P z → V z.1 z.2 = W z.1 z.2) :
    Joint K d k W := by
  obtain ⟨I,i,R,M,v,G,hc,hr,hf,hm⟩ := h
  refine ⟨I,i,R,M,v,fun z => G z ∧ P z,hc,hr,?_,fun z hz f => ?_⟩
  · have h : (∑ z, @ite ℕ (G z ∧ P z) (Classical.propDecidable _) 0 1) ≤
        (∑ z, if G z then 0 else 1) + ∑ z, if P z then 0 else 1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun z _ => by by_cases a : G z <;> by_cases b : P z <;> simp [a,b]
    apply (Nat.mul_le_mul_left (2^k) h).trans
    rw [Nat.mul_add]
    rw [pow_succ, mul_right_comm] at he hf
    omega
  · rw [hm z hz.1, hg z hz.2]

lemma Joint.masks [DecidableEq K] (h : Joint K d k V) (q : ℕ) :
    ∃ M : ℕ → Matrix X Y K, (∀ r, r < q → (M r).rank ≤ 2^d) ∧
      2^k * (∑ z : X × Y, if (∀ r : Fin q,
        M r.val z.1 z.2 = if V z.1 z.2 = r.val then 1 else 0) then 0 else 1) ≤
      Fintype.card (X × Y) := by
  obtain ⟨I,i,R,M,v,G,hc,hr,hf,hm⟩ := h
  let a : ℕ → ℕ → K := fun r w => if w = r then 1 else 0
  refine ⟨fun r => Matrix.of fun x y => ∑ b, a r (v b) * M b x y,
    fun r _ => (rk_sum M (fun b => a r (v b)) R hr).trans hc, ?_⟩
  apply le_trans _ hf
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : G z
  · split
    · exact Nat.zero_le _
    · rename_i hn
      exact (hn (fun r => hm z hz (a r.val))).elim
  · rw [ite_eq_right hz]
    split <;> omega

end PHCC

/-! Integer budgets for recursive grouping and sampling. The coefficient
of the square root in the modular estimate is independent of the block
size. The much larger constant in the exact estimate is paid on a
geometrically smaller number of digits. -/
namespace PHCC.Count

def width (B d : ℕ) := d+2*B+4
def scale (p : ℕ) := 262144*p^2
def E (p B d n k : ℕ) := width B d * scale p * Nat.sqrt (n*k)
def M (B d n k q : ℕ) := width B d * q + (d+1)*Nat.sqrt (n*k)/4096
def gap (p B : ℕ) := 4096 * (scale p + p) * (3*B+4)

theorem bigBlock (p : ℕ) : ∃ B : ℕ, 8 ≤ B ∧ 4 * gap p B ^ 2 ≤ 2^B := by
  let u := 4096*(scale p + p)
  let D := 64*(u+1)
  have hd : 64 ≤ D := by unfold D; omega
  have hg : 2*gap p (8*D) ≤ D^2 := by
    change 2*(u*(3*(8*D)+4)) ≤ D^2
    unfold D
    nlinarith
  have hp : D ≤ 2^D := (Nat.lt_two_pow_self).le
  refine ⟨8*D, by omega, ?_⟩
  calc
    4 * gap p (8*D) ^ 2 = (2*gap p (8*D))^2 := by ring
    _ ≤ (D^2)^2 := Nat.pow_le_pow_left hg _
    _ ≤ ((2^D)^2)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp _) _
    _ ≤ 2^(8*D) := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

variable {p n k d B q : ℕ}

lemma sqrt_shrink {m t z : ℕ} (h : z^2*(m*t) ≤ n*k) :
    z * Nat.sqrt (m*t) ≤ Nat.sqrt (n*k) := by
  rw [Nat.le_sqrt, mul_mul_mul_comm, ← sq z]
  exact (Nat.mul_le_mul_left _ (Nat.sqrt_le _)).trans h

lemma smaller_group (hB : 8 ≤ B) (hn : 2^B < n) :
    n/2^B + 1 < n ∧ n ≤ (n/2^B + 1)*2^B ∧ (n/2^B + 1)*2^B ≤ 2*n := by
  have hb : 256 ≤ 2^B := Nat.pow_le_pow_right (n := 2) (by decide) hB
  have ha := Nat.div_mul_le_self n (2^B)
  have hc := Nat.mul_le_mul_left (n/2^B) hb
  have hd := Nat.mod_add_div n (2^B)
  rw [mul_comm (2^B)] at hd
  rw [Nat.add_mul,one_mul]
  have := Nat.mod_lt n (show 0 < 2^B by positivity)
  omega

lemma grouped (hp : 2 ≤ p) (hk : 1 ≤ k) (hn : 2^B < n) (hb : 8 ≤ B)
    (hB : 4 * gap p B ^ 2 ≤ 2^B) (d a : ℕ) :
    E p B (d+B) (n/2^B+1) (k+1) +
    M B (p*(d+B)) (n/2^B+1) (k+1) (p^a) ≤ M B d n k (p^(a+1)) := by
  let n' := n/2^B+1
  have hq : width B (p*(d+B)) * p^a ≤ width B d * p^(a+1) := by
    rw [pow_succ', ← mul_assoc]
    apply Nat.mul_le_mul_right
    unfold width
    nlinarith
  have hs : gap p B * Nat.sqrt (n'*(k+1)) ≤ Nat.sqrt (n*k) := by
    apply sqrt_shrink
    have hc : n' * 2^B ≤ 2*n := (smaller_group hb hn).2.2
    have hx := Nat.mul_le_mul_left n' hB
    have hy := Nat.mul_le_mul (hx.trans hc) (by omega : k+1 ≤ 2*k)
    nlinarith only [hy]
  have hc : width B (d+B)*scale p + (p*(d+B)+1) ≤
      (d+1)*((scale p + p)*(3*B+4)) := by
    unfold width
    nlinarith [Nat.zero_le (B*d*scale p), Nat.zero_le (B*d*p)]
  have hw : width B (d+B)*scale p*Nat.sqrt (n'*(k+1)) +
      (p*(d+B)+1)*Nat.sqrt (n'*(k+1)) ≤ (d+1)*Nat.sqrt (n*k)/4096 := by
    rw [← add_mul, Nat.le_div_iff_mul_le (by decide)]
    apply le_trans _ (Nat.mul_le_mul_left (d+1) hs)
    apply (Nat.mul_le_mul_right 4096 (Nat.mul_le_mul_right _ hc)).trans
    unfold gap
    exact le_of_eq (by ring)
  unfold E M
  unfold n' at hw
  omega

lemma s_pos (hn : 1 ≤ n) (hk : 1 ≤ k) : 1 ≤ Nat.sqrt (n*k) := by
  rw [Nat.le_sqrt]
  exact Nat.mul_pos hn hk

lemma small (hp : 2 ≤ p) (hn : n < 256) (hn' : 1 ≤ n) (hk : 1 ≤ k)
    (hq : q ≤ p*(n*p+1)) (B d : ℕ) :
    M B d n k q ≤ E p B d n k := by
  have hq' : q+1 ≤ scale p := by
    unfold scale
    nlinarith [Nat.mul_le_mul_right (p*p) hn.le]
  have hs := s_pos hn' hk
  have hd : d+1 ≤ width B d := by unfold width; omega
  have hc := Nat.mul_le_mul_right (Nat.sqrt (n*k)) hd
  have hu := Nat.mul_le_mul_left (width B d) (Nat.mul_le_mul_right (Nat.sqrt (n*k)) hq')
  have hv := Nat.mul_le_mul_left (width B d*q) hs
  unfold M E
  simp only [add_mul,one_mul,mul_add,←mul_assoc] at hu
  omega

lemma sampled (hp : 2 ≤ p) (hk : 1 ≤ k) (hq : q ≤ p*(2^14*p*Nat.sqrt (n*k)+1))
    (hn : 1 ≤ n) (B d : ℕ) :
    M B d n (k+2) q + E p B d (n/256) (k+2) ≤ E p B d n k := by
  have hs := s_pos hn hk
  have hq' : 2*(q+4*Nat.sqrt (n*k)) ≤ scale p * Nat.sqrt (n*k) := by
    unfold scale
    nlinarith [Nat.mul_le_mul_right (Nat.sqrt (n*k)) (show 4 ≤ p^2 by nlinarith),
      Nat.mul_le_mul_left p hs, Nat.mul_le_mul_right (Nat.sqrt (n*k))
        (show p ≤ p^2 by nlinarith)]
  have hs' : 2 * Nat.sqrt (n/256*(k+2)) ≤ Nat.sqrt (n*k) := by
    apply sqrt_shrink
    nlinarith only [Nat.mul_le_mul (Nat.div_mul_le_self n 256) (show k+2 ≤ 3*k by omega)]
  have ht : Nat.sqrt (n*(k+2)) ≤ 4 * Nat.sqrt (n*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have hu := Nat.lt_succ_sqrt (n*k)
    simp only [Nat.succ_eq_add_one] at hu
    nlinarith [Nat.sqrt_le (n*(k+2)), Nat.mul_le_mul_left n (show k+2 ≤ 3*k by omega)]
  have hd : d+1 ≤ width B d := by unfold width; omega
  have ht' := Nat.mul_le_mul hd ht
  have h₁ := Nat.mul_le_mul_left (width B d) hq'
  have h₂ := Nat.mul_le_mul_left (width B d*scale p) hs'
  unfold M E
  simp only [mul_add,←mul_assoc] at h₁
  rw [← mul_assoc, mul_comm _ 2, mul_assoc] at h₂
  nlinarith only [h₁, h₂, ht', Nat.div_le_self ((d+1)*Nat.sqrt (n*(k+2))) 4096]

end PHCC.Count

/-! Exact and modular counting in the low-rank model. The modular
recursion splits off the low base-p digits of sums over disjoint blocks.
The exact recursion combines an estimate from a subsample with a residue.
Both calls into smaller blocks are at strictly smaller input length. -/
namespace PHCC
namespace Count
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
variable {n d k B q : ℕ}

lemma flat (K : Type) [Field K] (X Y : Type) [Fintype X] [Fintype Y] (d k : ℕ) :
    Joint K d k (fun (_ : X) (_ : Y) => 0) := by
  refine ⟨Unit,inferInstance,1, fun _ => Matrix.of fun _ _ => 1,fun _ => 0,fun _ => True,
    by simp; exact Nat.one_le_two_pow, fun _ => rk_ones, by simp, ?_⟩
  intro z _ f
  simp

lemma direct (p : ℕ) [Fact p.Prime] [CharP K p] (V : Fin n → X → Y → ℕ)
    (hn : n ≤ 2^B) (h : ∀ i, BinCost K d (V i)) (a k : ℕ) :
    Joint K (M B d n k (p^a)) k (fun x y => (∑ i, V i x y) % p^a) := by
  let q := p^a
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  let W := fun x y => ∑ i, V i x y
  refine ⟨Fin q,inferInstance,2^((d+B+1)*q),fun r =>
    Matrix.of fun x y => if W x y % q = r.val then 1 else 0,
    Fin.val,fun _ => True, ?_,?_,by simp,?_⟩
  · rw [Fintype.card_fin]
    apply (Nat.mul_le_mul_right _ (show q ≤ 2^q from Nat.lt_two_pow_self.le)).trans
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change q + (d+B+1)*q ≤ width B d*q + _
    unfold width
    nlinarith [Nat.zero_le ((d+1)*Nat.sqrt (n*k)/4096)]
  · exact fun r => residue_rank K p ⟨a,rfl⟩ (bin_group K V hn h) r.val
  · intro z _ f
    let b : Fin q := ⟨W z.1 z.2 % q, Nat.mod_lt _ hq⟩
    rw [Finset.sum_eq_single b]
    · simp [b,W,q]
    · intro i _ hi
      have he : W z.1 z.2 % q ≠ i.val := fun he => hi (Fin.ext he.symm)
      simp [he]
    · simp

private lemma close_unique {t M q a b : ℕ} (_hm : 0 < M) (ha : 2*Nat.dist t (M*a) < M*q)
    (hb : 2*Nat.dist t (M*b) < M*q) (he : a % q = b % q) : a = b := by
  have hx := Nat.dist.triangle_inequality (M*a) t (M*b)
  rw [Nat.dist_comm (M*a) t, Nat.dist_mul_left] at hx
  have hd : Nat.dist a b < q := Nat.lt_of_mul_lt_mul_left (by omega : M*Nat.dist a b < M*q)
  rcases le_total a b with h|h
  · have hq := Nat.ModEq.dvd' (show Nat.ModEq q a b from he)
    rw [Nat.dist_eq_sub_of_le h] at hd
    by_contra hn
    exact (Nat.le_of_dvd (by omega) hq).not_gt hd
  · have hq := Nat.ModEq.dvd' (show Nat.ModEq q b a from he.symm)
    rw [Nat.dist_eq_sub_of_le_right h] at hd
    by_contra hn
    exact (Nat.le_of_dvd (by omega) hq).not_gt hd

private noncomputable def decode (n m q r w : ℕ) : ℕ :=
  if h : ∃ j, j % q = r ∧ 2*Nat.dist (n*w) (m*j) < m*q then h.choose else 0

private lemma decode_ok {j w n m q : ℕ} (hm : 0 < m)
    (ht : 2*Nat.dist (n*w) (m*j) < m*q) : decode n m q (j % q) w = j := by
  have h : ∃ b, b % q = j % q ∧ 2*Nat.dist (n*w) (m*b) < m*q := ⟨j,rfl,ht⟩
  rw [decode, dite_eq_left h]
  exact close_unique hm h.choose_spec.2 ht h.choose_spec.1

private lemma recombine (p a v w : ℕ) :
    (v + p * (w % p^a)) % p^(a+1) = (v + p*w) % p^(a+1) := by
  rw [pow_succ']
  exact ((Nat.mod_modEq w (p^a)).mul_left' p).add_left v

def Modular (K : Type) [Field K] (p B n : ℕ) (X Y : Type) [Fintype X] [Fintype Y] : Prop :=
  ∀ (d k : ℕ) (V : Fin n → X → Y → ℕ), 1 ≤ k → (∀ i, BinCost K d (V i)) →
    ∀ a, Joint K (M B d n k (p^a)) k (fun x y => (∑ i, V i x y) % p^a)

def Exact (K : Type) [Field K] (p B n : ℕ) (X Y : Type) [Fintype X] [Fintype Y] : Prop :=
  ∀ (d k : ℕ) (V : Fin n → X → Y → ℕ), 1 ≤ k → (∀ i, BinCost K d (V i)) →
    (∀ i x y, V i x y < p) → Joint K (E p B d n k) k (fun x y => ∑ i, V i x y)

theorem counting (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (X Y : Type) [Fintype X] [Fintype Y] (hb : 8 ≤ B) (hB : 4 * gap p B ^ 2 ≤ 2^B)
    (n : ℕ) : Modular K p B n X Y ∧ Exact K p B n X Y := by
  have hp := (Fact.out : p.Prime).two_le
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hmod : Modular K p B n X Y := by
      intro d k V hk hc a
      by_cases hn : n ≤ 2^B
      · exact direct p V hn hc a k
      cases a with
      | zero =>
        simp only [pow_zero, Nat.mod_one]
        exact flat K X Y _ _
      | succ a =>
        obtain ⟨hsmall, hfit, _⟩ := smaller_group hb (lt_of_not_ge hn)
        obtain ⟨A,U,hA,hU,hlt,he⟩ := carry_group K p V hfit hc
        obtain ⟨h₁,h₂⟩ := ih _ hsmall
        have h := (h₂ _ (k+1) A (by omega) hA hlt).map₂
          (h₁ _ (k+1) U (by omega) hU a) (fun v w => (v+p*w)%p^(a+1))
        have eq : (fun x y => ((∑ i, A i x y)+p*((∑ i, U i x y)%p^a))%p^(a+1)) =
            fun x y => (∑ i, V i x y)%p^(a+1) := by
          funext x y
          rw [recombine,he]
        rw [eq] at h
        exact h.weaken (grouped hp hk (lt_of_not_ge hn) hb hB d a) le_rfl
    refine ⟨hmod, ?_⟩
    intro d k V hk hc hv
    by_cases hn : n = 0
    · subst n
      simp only [Finset.univ_eq_empty,Finset.sum_empty]
      exact flat K X Y _ _
    by_cases hs : n < 256
    · obtain ⟨a,ha,ha'⟩ := prime_cover p (n*p) Fact.out
      have he : (fun x y => (∑ i, V i x y)%p^a) = (fun x y => ∑ i, V i x y) := by
        funext x y
        apply Nat.mod_eq_of_lt
        have hh : (∑ i, V i x y) ≤ n*p := by
          simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hv i x y).le)
        omega
      have h := hmod d k V hk hc a
      rw [he] at h
      exact h.weaken (small hp hs (by omega) hk ha' B d) le_rfl
    obtain ⟨a,ha,ha'⟩ := prime_cover p (2^14*p*Nat.sqrt (n*k)) Fact.out
    have hm : 0 < n/256 := by omega
    obtain ⟨σ,hσ⟩ := rank_sample V hv hm (by omega) (by omega) hk (Nat.le_of_succ_le ha)
    have h := (hmod d (k+2) V (by omega) hc a).map₂
      ((ih (n/256) (by omega)).2 d (k+2) (fun i => V (σ i)) (by omega)
        (fun i => hc _) (fun i => hv _)) (decode n (n/256) (p^a))
    apply Joint.weaken (d := M B d n (k+2) (p^a) + E p B d (n/256) (k+2)) (k := k) _
      (sampled hp hk ha' (by omega) B d) le_rfl
    exact h.correct (P := fun z => 2 * Nat.dist (n * ∑ i, V (σ i) z.1 z.2)
        (n/256 * ∑ i, V i z.1 z.2) < n/256*p^a)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (by omega : k+1 ≤ k+2))).trans hσ)
      (fun _ he => decode_ok hm he)

end Count
end PHCC
