import Lifting.Quantum.Circuit
import Lifting.Quantum.Star0
noncomputable section
namespace Quantum
open Finset Balanced Balanced.Swap
open scoped BigOperators
variable {n d e : ℕ} {f g : Word n → ℝ}
lemma high (hf : DegreeLT d f) (s : Masks n) (hn : d ≤ s.card) : fourier f s = 0 := by
  induction hf with
  | zero => simp [fourier]
  | depends r hs f hf =>
    obtain ⟨i,hsi,hi⟩ : ∃ i ∈ s, i ∉ r := by
      by_contra! he
      have hu := card_le_card (show s ⊆ r from he)
      omega
    let t : Word n := fun j => if j = i then true else false
    have h : (fun z => f (shift z t)) = f := by
      funext z
      refine hf _ _ fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [shift, t, hji]
    have ht : chi s t = -1 := by
      unfold chi
      rw [prod_eq_single_of_mem i hsi]
      · simp [t,sgn]
      · intro j _ hj; simp [t,hj,sgn]
    have u := fourier_shift f s t
    rw [h,ht] at u
    linarith
  | add _ _ ih ig =>
    simp only [fourier,add_mul,expect_add_distrib] at *
    rw [ih,ig,add_zero]
  | smul a _ ih =>
    simp only [fourier,mul_assoc,← mul_expect] at *
    rw [ih,mul_zero]

lemma prodLow (hf : DegreeLT d f) (hg : DegreeLT e g) :
    DegreeLT (d+e) (fun z => f z * g z) := by
  induction hf with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ ih ik => simp only [add_mul]; exact .add ih ik
  | smul a _ ih => simp only [mul_assoc]; exact .smul a ih
  | depends s hs f hf =>
    induction hg with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ ih ik => simp only [mul_add]; exact .add ih ik
    | smul a _ ih => simp only [mul_left_comm (f _) a]; exact .smul a ih
    | depends t ht g hg =>
      refine .depends (s ∪ t) ((card_union_le s t).trans_lt (Nat.add_lt_add hs ht)) _ ?_
      intro x y h
      rw [hf x y (fun i hi => h i (mem_union_left _ hi)),
          hg x y (fun i hi => h i (mem_union_right _ hi))]

variable {I : Type} [Fintype I]
abbrev Wave (n : ℕ) (I : Type) := Obs n → I → ℝ
def pack (x : Wave n I) : Vec (Obs n × I) :=
  fun p => Real.sqrt ((Fintype.card (Obs n) : ℝ)⁻¹) * x p.1 p.2
lemma pack_ip (x y : Wave n I) :
    ip (pack x) (pack y) = 𝔼 w, ∑ i, x w i*y w i := by
  simp only [ip,pack,Fintype.sum_prod_type,mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _),← sq,
    Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card (Obs n) : ℝ)⁻¹), ← Finset.mul_sum,
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

lemma pack_err (x y : Wave n I) :
    err (pack x) (pack y) = 𝔼 w, ∑ i, (x w i-y w i)^2 := by
  simp only [err,pack,Fintype.sum_prod_type,← mul_sub,mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card (Obs n) : ℝ)⁻¹), ← Finset.mul_sum,
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

def spec (x : Wave n I) : Wave n (Masks n × I) :=
  fun w p => fourier (fun t => x (act t w) p.2) p.1

lemma spec_ip (x y : Wave n I) :
    ip (pack (spec x)) (pack (spec y)) = ip (pack x) (pack y) := by
  have h (u : Wave n I) : ip (pack (spec u)) (pack (spec u)) = ip (pack u) (pack u) := by
    rw [pack_ip,pack_ip]
    simp only [spec,Fintype.sum_prod_type,← sq]
    let F := fun w => ∑ i, u w i ^ 2
    calc
      _ = 𝔼 w, 𝔼 t, F (act t w) := by
        refine expect_congr rfl fun w _ => ?_
        rw [sum_comm]
        simp only [parseval,F,expect_sum_comm]
      _ = _ := by
        rw [expect_comm]
        have hact (t : Word n) : (𝔼 w, F (act t w)) = 𝔼 w, F w :=
          Fintype.expect_equiv (Function.Involutive.toPerm _ (act_twice t)) _ _ fun _ => rfl
        simp_rw [hact]
        rw [Fintype.expect_const]
  have sub (a b : Wave n I) :
      ip (pack (a-b)) (pack (a-b)) = err (pack a) (pack b) := by
    simp [pack_ip,pack_err,sq]
  have sp : spec (x-y) = spec x - spec y := by
    funext w p; simp [spec,fourier,sub_mul,expect_sub_distrib]
  have hs := h (x-y)
  have sub' : ip (pack (spec x-spec y)) (pack (spec x-spec y)) =
      err (pack (spec x)) (pack (spec y)) := by simp [pack_ip,pack_err,sq]
  rw [sp,sub',sub,pol,pol,h,h] at hs
  linarith

def rotate (z : Word n) (x : Wave n I) := fun w => x (act z w)
omit [Fintype I] in
lemma spec_rot (x : Wave n I) (z : Word n) (w : Obs n) (p : Masks n × I) :
    spec (rotate z x) w p = spec x w p * chi p.1 z := by
  have ha (t) : act z (act t w) = act (shift t z) w := by
    funext i; simp [act,shift]
  simp only [spec,rotate,ha]
  exact fourier_shift (fun t => x (act t w) p.2) _ _

def trim (d : ℕ) (p : Obs n × Masks n × I) : Masks n :=
  if p.2.1.card < d then p.2.1 else ∅

omit [Fintype I] in
lemma costTrim (p : Obs n × Masks n × I) : (trim d p).card ≤ d := by
  unfold trim; split; omega; simp

lemma switch_bound (x l : Wave n I) (z : Word n)
    (hl : ∀ w i, DegreeLT d (fun t => l (act t w) i)) :
    err (fun p => pack (spec x) p * chi (trim d p) z) (pack (spec (rotate z x))) ≤
       4 * err (pack x) (pack l) := by
  have hs : err (pack x) (pack l) = err (pack (spec x)) (pack (spec l)) := by
    rw [pol,pol,spec_ip,spec_ip,spec_ip]
  rw [hs,err,err,Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  have ht : pack (spec (rotate z x)) p = pack (spec x) p * chi p.2.1 z := by
    simp only [pack,spec_rot,mul_assoc]
  rw [ht,trim]
  split
  · rw [sub_self,zero_pow (by decide : 2 ≠ 0)]; positivity
  · rename_i h
    have h0 : pack (spec l) p = 0 := by
      unfold pack spec; rw [high (hl _ _) _ (le_of_not_gt h),mul_zero]
    rw [h0,sub_zero,show chi ∅ z = 1 by simp [chi],mul_one]
    have hz := chiSq p.2.1 z
    rcases sq_eq_one_iff.mp hz with h|h <;> rw [h] <;> nlinarith

theorem translate {x l : Word n → Wave n I} {b E : ℝ} {q : ℕ}
    (h : Near q (fun z => pack (x z)) E)
    (hl : ∀ z w i, DegreeLT d (fun t => l z (act t w) i))
    (he : ∀ z, err (pack (x z)) (pack (l z)) ≤ b) :
    Near (q+d) (fun z => pack (fun w => x z (turn z w))) (2*E+2*(4*b)) := by
  have h1 : Near q (fun z => pack (spec (x z))) E :=
    h.free (fun _ _ => (spec_ip _ _).symm)
  have h2 : Near (q+d) (fun z => pack (spec (rotate z (x z)))) (2*E+2*(4*b)) :=
    (h1.phase (trim d) costTrim).change (fun z =>
      (switch_bound (x z) (l z) z (hl z)).trans (by gcongr; exact he z))
  apply h2.free
  intro z t
  rw [spec_ip,pack_ip,pack_ip]
  let o : Word n := fun _ => false
  have eq (z : Word n) (w : Obs n) : act z (turn o w) = turn z w := by
    funext i
    simp [act,turn,o,flip]
  rw [← turn_avg o (fun w => ∑ i, rotate z (x z) w i * rotate t (x t) w i)]
  simp only [rotate,eq]
end Quantum
