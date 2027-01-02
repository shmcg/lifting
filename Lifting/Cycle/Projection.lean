module
public import Lifting.Cycle.Scheme

/-!
# Tensorizing a local scheme
A factor may depend on its own label, since that label selects a submatrix.
We place the labeled spaces in disjoint blocks to reuse the four-bit selection lemma.
-/

@[expose] public section
noncomputable section
namespace AlgebraicCycle
open Finset FourBit.Algebra

section Labels

variable {K X A S I J : Type*} [Field K] [Fintype X] [Fintype S] [Fintype A]
variable [Fintype I] [DecidableEq I] [DecidableEq A] [Fintype J]

def place (a : A) : (X → K) →ₗ[K] (A × X → K) where
  toFun u p := if p.1 = a then u p.2 else 0
  map_add' := by intro u v; ext p; by_cases h : p.1 = a <;> simp [h]
  map_smul' := by intro c u; ext p; by_cases h : p.1 = a <;> simp [h]

theorem labeled (p : A → I → ℝ) (q : S → ℝ) (a : S → A) (i : S → I)
    (law : ∀ b j, (∑ s, if (a s,i s) = (b,j) then q s else 0) = p b j)
    (hq : ∀ s, 0 < q s)
    (f d : A → I → X → K)
    (dual : ∀ b j k, (∑ x, d b j x * f b k x) = if j = k then 1 else 0)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (u : A → J → X → K) :
    ∃ (c : S → ℝ) (L : S → (X → K) →ₗ[K] K),
      (∀ s, 0 ≤ c s) ∧
      (∑ s, q s * c s) ≤ (∑ s, q s) * (∑ j, w j) ∧
      (∀ s, 0 < p (a s) (i s)) ∧
      (∀ s, L s (f (a s) (i s)) = 1) ∧
      (∀ s k, L s (f (a s) k) ≠ 0 → p (a s) k ≤ p (a s) (i s)) ∧
      (∀ s k j, L s (f (a s) k * u (a s) j) ≠ 0 →
        w j * p (a s) k ≤ p (a s) (i s) * c s) := by
  let U : J → A × X → K := fun j z => u z.1 j z.2
  obtain ⟨c,L,hc,ch,hpos,diag,tri,kill⟩ :=
    one_side p q a i law hq (fun b k => place b (f b k))
      (fun b k z => d b k z.2) (by
        intro b j k
        simp [Fintype.sum_prod_type, place, mul_ite, sum_ite_irrel, dual]) w hw U
  refine ⟨c, fun s => (L s).comp (place (a s)), hc,ch,hpos,diag,tri,?_⟩
  intro s k j h
  apply kill s k j
  have heq : place (a s) (f (a s) k) * U j = place (a s) (f (a s) k * u (a s) j) := by
    ext ⟨b,x⟩
    by_cases e : b = a s <;> simp [place,U,e]
  rw [heq]
  exact h

end Labels

namespace Scheme
variable {X Y N K S A B T J : Type*} [Field K] {g : X → Y → Bool} {l : ℝ}
  [Fintype S] [Fintype T] [Zero T] [DecidableEq T] [DecidableEq A] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype J]
variable (D : Scheme g K l S A B T)

def rIx (s : N → S) (k : N → T) := fun n => D.ri (s n) (k n)
def cIx (s : N → S) (k : N → T) := fun n => D.ci (s n) (k n)
def rows (s : N → S) (k : N → T) := tensor D.e (D.left ∘ s) (D.rIx s k)
def cols (s : N → S) (k : N → T) := tensor D.h (D.right ∘ s) (D.cIx s k)
def rMap (a : N → A) (x : N → Fin 3) : N → X := fun n => D.row (a n) (x n)
def cMap (b : N → B) (y : N → Bool) : N → Y := fun n => D.col (b n) (y n)
def support (k : N → T) := univ.filter fun n => k n ≠ 0
def charge (s : N → S) := ∏ n, D.wt (s n)
def joint (s : N → S) (k : N → T) :=
  mass D.μ (D.left ∘ s) (D.rIx s k) * mass D.ν (D.right ∘ s) (D.cIx s k)

theorem nμ (a : A) (i : Fin 3) : 0 ≤ D.μ a i := by
  rw [← D.row_law]
  exact sum_nonneg fun s _ => by split <;> first | exact (D.pos s).le | exact le_rfl

theorem nν (b : B) (i : Bool) : 0 ≤ D.ν b i := by
  rw [← D.col_law]
  exact sum_nonneg fun s _ => by split <;> first | exact (D.pos s).le | exact le_rfl

omit [DecidableEq N] in
theorem joint_gain (hl : 1 < l) (s : N → S) (k : N → T) :
    l ^ (support k).card * D.joint s 0 ≤ D.joint s k := by
  have eq : l ^ (support k).card = ∏ n, if k n = 0 then (1:ℝ) else l := by
    unfold support
    rw [← prod_const, prod_filter]
    simp only [ne_eq, ite_not]
  rw [eq]
  unfold joint mass
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro n _
    exact mul_nonneg (by split <;> first | exact zero_le_one | exact (zero_lt_one.trans hl).le)
      (mul_nonneg (D.nμ _ _) (D.nν _ _))
  · intro n _
    exact D.gain (s n) (k n)

variable [Nonempty S] [Fintype A] [Fintype B]

theorem project (hl : 1 < l) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (u : J → (N → X) → K) (v : J → (N → Y) → K) :
    ∃ (s : N → S) (L : ((N → Fin 3) → K) →ₗ[K] K) (P : ((N → Bool) → K) →ₗ[K] K),
      L (D.rows s 0) * P (D.cols s 0) = 1 ∧
      (∀ k, k ≠ 0 → L (D.rows s k) * P (D.cols s k) = 0) ∧
      ∀ j k, L (D.rows s k * (u j ∘ D.rMap (D.left ∘ s))) *
          P (D.cols s k * (v j ∘ D.cMap (D.right ∘ s))) ≠ 0 →
        (w j)^2 * l ^ (support k).card ≤ (∑ j, w j)^2 := by
  have hq : ∀ s : N → S, 0 < D.charge s := fun _ => prod_pos (fun _ _ => D.pos _)
  obtain ⟨a,L,ha,ca,pa,da,ta,ka⟩ :=
    labeled (mass D.μ) D.charge (fun s : N → S => D.left ∘ s) (fun s => D.rIx s 0)
      (law_tensor D.μ D.wt D.left (fun s => D.ri s 0) D.row_law) hq
      (tensor D.e) (tensor D.ed) (dual_tensor D.e D.ed D.e_dual) w hw
      (fun b j => u j ∘ D.rMap b)
  obtain ⟨b,P,hb,cb,pb,db,tb,kb⟩ :=
    labeled (mass D.ν) D.charge (fun s : N → S => D.right ∘ s) (fun s => D.cIx s 0)
      (law_tensor D.ν D.wt D.right (fun s => D.ci s 0) D.col_law) hq
      (tensor D.h) (tensor D.hd) (dual_tensor D.h D.hd D.h_dual) w hw
      (fun b j => v j ∘ D.cMap b)
  obtain ⟨s,hs⟩ := pick D.charge a b _ hq ha hb ca cb
  have pos : 0 < D.joint s 0 := mul_pos (pa s) (pb s)
  have nn (k : N → T) : 0 ≤ mass D.ν (D.right ∘ s) (D.cIx s k) :=
    prod_nonneg fun _ _ => D.nν _ _
  refine ⟨s,L s,P s,?_,?_,?_⟩
  · unfold rows cols
    rw [da,db,one_mul]
  · intro k hk
    by_contra hh
    have le : D.joint s k ≤ D.joint s 0 :=
      mul_le_mul (ta s _ (left_ne_zero_of_mul hh)) (tb s _ (right_ne_zero_of_mul hh))
        (nn _) (pa _).le
    have hd : 0 < (support k).card := by
      obtain ⟨n, hn⟩ := Function.ne_iff.mp hk
      exact card_pos.mpr ⟨n,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
    exact (not_lt.mpr ((D.joint_gain hl s k).trans le))
      (lt_mul_of_one_lt_left pos (one_lt_pow₀ hl hd.ne'))
  · intro j k hne
    refine le_of_mul_le_mul_right ?_ pos
    calc
      _ = (w j)^2 * (l ^ (support k).card * D.joint s 0) := mul_assoc _ _ _
      _ ≤ (w j)^2 * D.joint s k := mul_le_mul_of_nonneg_left (D.joint_gain hl s k) (sq_nonneg _)
      _ ≤ (a s * b s) * D.joint s 0 := by
        have hh := mul_le_mul (ka s (D.rIx s k) j (left_ne_zero_of_mul hne))
          (kb s (D.cIx s k) j (right_ne_zero_of_mul hne)) (mul_nonneg (hw j) (nn k))
          (mul_nonneg (pa s).le (ha s))
        unfold joint
        convert hh using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs pos.le
end Scheme
end AlgebraicCycle
