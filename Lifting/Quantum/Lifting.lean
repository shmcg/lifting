import Lifting.Quantum.Play
/-! Query-to-communication lifting for real quantum protocols. -/
noncomputable section
namespace Quantum
open Finset Matrix Balanced Balanced.Swap Real
open scoped BigOperators MatrixOrder
set_option maxHeartbeats 1200000
variable {n q d r s l : ℕ} {Z R : Type} [Fintype Z] [Fintype R] [DecidableEq R] [Nonempty R]
  {D u K k : ℝ}

/-- Initial history index is a Schmidt index. The passive factor is an
orthonormal family, and the first speaker's Gram is an arbitrary density. -/
def Protocol (s r q : ℕ) (P : Answers n Z) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
    (ρ : Matrix R R ℝ), Fintype.card R ≤ 2^s ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧
      Play n Z (fun _ => ρ) (fun _ => 1) r q P

omit [Fintype R] [Nonempty R] [DecidableEq R] in
lemma avg_const (A : Matrix R R ℝ) (w : Obs n) :
    avg (fun _ => A) w = A := by
  rw [avg,← Finset.sum_smul,dist_sum,one_smul]

omit [Nonempty R] in
lemma start (ρ : Matrix R R ℝ) (ht : ρ.trace = 1) :
    AtCut (n:=n) 0 0 (fun _ => ρ) (fun _ => (1 : Matrix R R ℝ)) := by
  let v : Vec Unit := fun _ => 1
  have hv : ip v v = 1 := by simp [ip,v]
  refine ⟨Unit,inferInstance,fun _ => v,?_,fun z t => ?_⟩
  · refine ⟨Unit,inferInstance,fun _ => pad Unit v,.start _ ((padIp v v).trans hv),?_⟩
    intro z; simp [err]
  · simp only [hv,link,avg_const,conjTranspose_one,Matrix.one_mul,Fintype.expect_const]
    simpa [dot,Matrix.one_apply,Matrix.trace] using ht.symm

omit [Nonempty R] in
lemma initGood (hd : 1 ≤ D) (hr : (Fintype.card R : ℝ) ≤ D) (hd' : 0 < d) (u : ℝ) :
    Good (n:=n) (fun _ => (1 : Matrix R R ℝ)) (fun _ => (1 : Matrix R R ℝ)) d D u := by
  have h : Fits (n:=n) (fun _ => (1 : Matrix R R ℝ)) (fun _ => (1 : Matrix R R ℝ)) := by
    intro w; rw [avg_const,conjTranspose_one,Matrix.one_mul]
  refine ⟨h,frobFits h (fun x => by rw [trace_one]; nlinarith),
    fun _ => 1,fun i j => .depends ∅ (by simpa) _ (fun _ _ _ => rfl),?_⟩
  simp [frobSq,sq_nonneg]

lemma Protocol.prepared {P : Answers n Z} (h : Protocol s r q P)
    (hs : Supply n d (2^(s+q)) u) (hd : 0 < d) (hu : 0 ≤ u) :
    Prepared (r*(d+d)) (law P) (2^r*toll (2^(s+q)) u) := by
  obtain ⟨R,_,_,_,ρ,hR,_,ht,hp⟩ := h
  have hc : 1 ≤ (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : (Fintype.card R : ℝ) * 2^q ≤ 2^(s+q) := by
    rw [pow_add]; gcongr; exact_mod_cast hR
  have ha : Small (n:=n) (fun _ => ρ) := fun _ => ht.trans_le hc
  have hb : Small (n:=n) (fun _ => (1 : Matrix R R ℝ)) := fun _ => trace_one.le
  have hD : (1:ℝ) ≤ 2^(s+q) := one_le_pow₀ (by norm_num)
  have hr' := (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=q))).trans hr
  simpa only [zero_add] using hp.simulate hD hu hs hr hc ha hb
    (initGood hD hr' hd u) (start ρ ht)

/-- Exact dyadic target accuracy. -/
def eps (l : ℕ) := ((2:ℝ)^l)⁻¹
lemma eps_pos (l : ℕ) : 0 < eps l := by unfold eps; positivity
lemma eps_le (l : ℕ) : eps l ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma enough (hd : 1 ≤ D) (hr : (2:ℝ)^r ≤ D) (hu : 0 ≤ u)
    (h : 1024 * D^6*u ≤ eps l ^ 2) :
    (2:ℝ)^r * toll D u ≤ eps l ^ 2/9 := by
  have h1 : 1 ≤ D^6 := one_le_pow₀ hd
  have h2 : 0 ≤ D := by linarith
  have hv : u ≤ 1 := by
    nlinarith [eps_le l,eps_pos l,mul_nonneg (sub_nonneg.mpr h1) hu]
  have h3 : D^2 ≤ D^5 := pow_le_pow_right₀ hd (by decide)
  have he : D^2*u^2 ≤ D^5*u :=
    mul_le_mul h3 (by nlinarith) (sq_nonneg _) (by positivity)
  have ht : toll D u ≤ 80*D^5*u := by
    unfold toll loss
    linarith only [he]
  have hn : 0 ≤ toll D u := by unfold toll loss; positivity
  linarith only [h,mul_le_mul hr ht hn h2,sq_nonneg (eps l)]

lemma accuracy (hk : 0 < k) (hK : 0 < K) :
    ∃ L : ℕ, 0 < L ∧ ∀ m l : ℕ,
      let D := (2:ℝ)^m
      let d := L * (m+l+1)
      1024*D^6*(D^2*(D+1)*(K*exp (-k*d))) ≤ eps l ^ 2 := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((2048*K+512)/k)
  have ha := (div_lt_iff₀ hk).mp hL
  have hb : 2048*K+512 ≤ exp (k*L) := by linarith [add_one_le_exp (k*L)]
  refine ⟨L,by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < (2048*K+512)/k) hL),?_⟩
  intro m l D d
  have h₁ : 2048*K ≤ exp (k*L) := by linarith
  have h₂ : (2:ℝ)^9 ≤ exp (k*L) := by norm_num; linarith
  have h₃ : (2:ℝ)^2 ≤ exp (k*L) := by norm_num; linarith
  have hd : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hh : 2048*K * D^9 * ((2:ℝ)^l)^2 ≤ exp (k*d) := by
    rw [show k*(d:ℝ) = k*L + (m:ℝ)*(k*L) + (l:ℝ)*(k*L) by unfold d; push_cast; ring,
      exp_add,exp_add,exp_natCast_mul,exp_natCast_mul]
    unfold D
    rw [← pow_mul,← pow_mul (2:ℝ) l, Nat.mul_comm m, Nat.mul_comm l, pow_mul, pow_mul]
    gcongr
  rw [neg_mul,exp_neg,eps,inv_pow]
  have hD : 0 < D := by linarith
  apply le_trans (b:=2048*K*D^9*(exp (k*d))⁻¹)
  · have ht := mul_le_mul_of_nonneg_left (show D+1 ≤ 2*D by linarith)
      (show 0 ≤ 1024*D^8*K*(exp (k*d))⁻¹ by positivity)
    linarith only [ht]
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div]
  exact (le_div_iff₀ (by positivity)).mpr hh

lemma count {Z : Type} [Fintype Z] {P : Answers n Z} (h : Protocol s r q P) :
    r ≤ q := by
  obtain ⟨_,_,_,_,_,_,_,_,ht⟩ := h
  exact ht.rounds

/-- For s = 0 this is ordinary unassisted two-way lifting. -/
theorem two_way :
    ∃ L : ℕ, 0 < L ∧ ∀ {n s r q l : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
      [Nonempty Z] (P : Answers n Z), Protocol s r q P →
      Samples (r * (L * (s+q+l+1))) (law P) (eps l) := by
  obtain ⟨K,k,hK,hk,hs⟩ := supply
  obtain ⟨L,hL,hacc⟩ := accuracy hk hK
  refine ⟨L+L,by omega,?_⟩
  intro n s r q l Z _ _ _ P h
  let D := (2:ℝ)^(s+q)
  let d := L*(s+q+l+1)
  let u := D^2*(D+1)*(K*exp (-k*d))
  have hd : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hu : 0 ≤ u := by unfold u D; positivity
  have hcost : (2:ℝ)^r ≤ D :=
    pow_le_pow_right₀ (by norm_num) ((count h).trans (Nat.le_add_left _ _))
  have hx := h.prepared (hs n d D hd) (by unfold d; positivity) hu
  rw [add_mul]
  exact hx.samples (eps_pos _).le (eps_le _) (enough hd hcost hu (hacc _ _))

/-- Partial functions are represented by a promise set and an arbitrary
extension outside it. The query algorithm is constrained only on the promise. -/
def Decides (f : Word n → Bool) (S : Set (Word n)) (b : ℝ) (Q : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (x : Word n → Vec I) (label : I → Bool),
  Run n Q x ∧ ∀ z ∈ S, b ≤ prob (x z) label (f z)

def Solves (f : Word n → Bool) (S : Set (Word n)) (b : ℝ) (P : Answers n Bool) :=
  ∀ x y, g x y ∈ S → b ≤ P (f (g x y)) x y

lemma promised {f : Word n → Bool} {S : Set (Word n)} {b : ℝ} {P : Answers n Bool}
    (h : Solves f S b P) (z : Word n) (hz : z ∈ S) : b ≤ law P z (f z) := by
  have h1 : fiber (fun _ _ : Input n => 1) z = 1 := by
    rw [← fiber_eq]
    simp only [mul_one,← Finset.mul_sum,dist_sum,Fintype.expect_const]
  have hh : b * fiber (fun _ _ : Input n => 1) z ≤ law P z (f z) := by
    unfold law fiber
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [Finset.mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split
    · rename_i he
      have hx := h x y (he.symm ▸ hz)
      simpa [he] using hx
    · simp
  simpa [h1] using hh

theorem lifting :
    ∃ L : ℕ, 0 < L ∧ ∀ {n s r q : ℕ} (P : Answers n Bool)
      (f : Word n → Bool) (S : Set (Word n)), Protocol s r q P →
      Solves f S (2/3) P → Decides f S (3/5) (r * (L * (s+q+5))) := by
  obtain ⟨L,hL,h⟩ := two_way
  refine ⟨L,hL,?_⟩
  intro n s r q P f S hp hf
  obtain ⟨I,_,x,y,hx,he⟩ := h (l:=4) P hp
  refine ⟨I,inferInstance,x,y,hx,fun z hz => ?_⟩
  have hl := (abs_le.mp (he z {f z})).1
  norm_num [eps] at hl
  linarith [promised hf z hz]

end Quantum
