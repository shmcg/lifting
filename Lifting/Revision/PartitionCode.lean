import Lifting.Revision.PartitionGame
import Mathlib.Data.ZMod.Basic

/-! We retain the zero column of the simplex syndrome, using n=9d letters.
Explicit translations prove independence of every set of fewer than d bits. -/
noncomputable section
namespace PartitionGap
open Finset Balanced
open scoped BigOperators
abbrev Vec (r : ℕ) := Fin r → ZMod 2

structure Code (n d r : ℕ) where
  S : Finset (Fin n)
  size : S.card = d
  x : Vec r ↪ Fin n
  separate : ∀ a, x a ∉ S
  spare : 2 * d < 2^r

variable {n d r l : ℕ}
lemma vec_card (r : ℕ) : Fintype.card (Vec r) = 2^r := by
  simp [Vec, ZMod.card]

lemma code_exists (hd : 4 ≤ d) (hr : 2^r = 8*d) : Nonempty (Code (9*d) d r) := by
  let e : Fin d ⊕ Vec r ≃ Fin (9*d) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,vec_card,Fintype.card_fin,Fintype.card_fin]; omega)
  let y : Fin d → Fin (9*d) := fun i => e (Sum.inl i)
  let z : Vec r ↪ Fin (9*d) := ⟨fun a => e (Sum.inr a),
    fun a b h => Sum.inr.inj (e.injective h)⟩
  have hy : Function.Injective y := fun _ _ h => Sum.inl.inj (e.injective h)
  refine ⟨⟨univ.image y, ?_, z, ?_, by omega⟩⟩
  · simp [card_image_of_injective _ hy]
  · intro a h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact Sum.inl_ne_inr (e.injective hi)

lemma row_surj (hl : l ≤ 2*d) (hd : 4 ≤ d) (hr : 2^r = 8*d) :
    ∃ p : Vec r → Row l, Function.Surjective p := by
  have hh : Fintype.card (Row l) ≤ Fintype.card (Vec r) := by
    rw [vec_card,hr]; simp [Row, GroupId]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
  exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩

def bitFlip (i : Fin n) : Equiv.Perm (Word n) :=
  Function.Involutive.toPerm (fun z j => if j = i then !z j else z j) (by
    intro z; funext j; by_cases h : j = i <;> simp [h])

lemma bitFlip_self (z : Word n) (i : Fin n) : bitFlip i z i = !z i := by
  change (if i = i then !z i else z i) = _
  simp
lemma bitFlip_ne (z : Word n) {i j : Fin n} (h : j ≠ i) : bitFlip i z j = z j := by
  change (if j = i then !z j else z j) = _
  simp [h]

lemma chi_flip (s : Finset (Fin n)) (i : Fin n) (z : Word n) :
    chi s (bitFlip i z) = if i ∈ s then -chi s z else chi s z := by
  unfold chi
  by_cases h : i ∈ s
  · rw [ite_eq_left h, ← prod_erase_mul s _ h, ← prod_erase_mul s (fun j => sgn (z j)) h]
    have hh : (∏ j ∈ s.erase i, sgn (bitFlip i z j)) = ∏ j ∈ s.erase i, sgn (z j) :=
      prod_congr rfl fun j hj => by rw [bitFlip_ne z (mem_erase.mp hj).1]
    rw [hh,bitFlip_self]; cases z i <;> simp [sgn]
  · rw [ite_eq_right h]
    exact prod_congr rfl fun j hj => by rw [bitFlip_ne z (ne_of_mem_of_not_mem hj h)]

lemma chi_mean (s : Finset (Fin n)) (h : 0 < s.card) : (𝔼 z, chi s z) = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp h
  have he := Fintype.expect_equiv (bitFlip i) (fun z => -chi s z) (chi s)
    (fun z => by rw [chi_flip,ite_eq_left hi])
  rw [expect_neg_distrib] at he
  linarith

namespace Code
variable (C : Code n d r)

def t (z : Word n) : Bool := decide (chi C.S z = -1)

lemma t_sign (z : Word n) : sgn (C.t z) = chi C.S z := by
  have h : |chi C.S z| = 1 := by
    rw [chi,abs_prod]
    exact prod_eq_one (fun i _ => by cases z i <;> norm_num [sgn])
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h <;> norm_num [t,h,sgn]

lemma t_flip (z : Word n) (i : Fin n) :
    C.t (bitFlip i z) = if i ∈ C.S then !C.t z else C.t z := by
  have he := C.t_sign (bitFlip i z)
  rw [chi_flip, ← C.t_sign z] at he
  cases h1 : C.t (bitFlip i z) <;> cases h2 : C.t z <;> by_cases h : i ∈ C.S <;>
    norm_num [h,h1,h2,sgn] at he
  all_goals simp_all

def s (z : Word n) : Vec r := ∑ a, if z (C.x a) then a else 0

lemma s_flip_mem (z : Word n) (i : Fin n) (hi : i ∈ C.S) : C.s (bitFlip i z) = C.s z := by
  exact sum_congr rfl fun a _ => by rw [bitFlip_ne z (ne_of_mem_of_not_mem hi (C.separate a)).symm]

lemma add_self (v : Vec r) : v + v = 0 := by
  funext i; change v i + v i = 0
  have h : ∀ a : ZMod 2, a+a=0 := by decide
  exact h _

lemma s_flip (z : Word n) (a : Vec r) : C.s (bitFlip (C.x a) z) = C.s z + a := by
  unfold s
  rw [← sum_erase_add univ _ (mem_univ a), ← sum_erase_add univ
    (fun b => if z (C.x b) then b else (0:Vec r)) (mem_univ a)]
  have h : (∑ b ∈ univ.erase a, if bitFlip (C.x a) z (C.x b) then b else (0:Vec r))
        = ∑ b ∈ univ.erase a, if z (C.x b) then b else 0 := by
    apply sum_congr rfl
    intro b hb
    rw [bitFlip_ne z (C.x.injective.ne (mem_erase.mp hb).1)]
  rw [h,bitFlip_self,add_assoc]
  cases z (C.x a) <;> simp [add_self]

lemma free_pair (U : Finset (Fin n)) (hu : U.card < d) (v : Vec r) :
    ∃ a b, C.x a ∉ U ∧ C.x b ∉ U ∧ a + b = v := by
  classical
  let f := Function.invFun C.x
  have hf : ∀ a, f (C.x a) = a := Function.leftInverse_invFun C.x.injective
  let B := U.image f
  have hb : B.card ≤ U.card := card_image_le
  have hc : (B ∪ B.image (fun a => v-a)).card < (univ : Finset (Vec r)).card := by
    rw [card_univ,vec_card]
    have h1 := card_union_le B (B.image (fun a => v-a))
    have h2 : (B.image (fun a => v-a)).card ≤ B.card := card_image_le
    have := C.spare
    omega
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hc
  have hin (b : Vec r) (h : C.x b ∈ U) : b ∈ B := mem_image.mpr ⟨_,h,hf b⟩
  refine ⟨a,v-a,fun h => ha (mem_union_left _ (hin a h)),?_,by simp⟩
  intro h
  exact ha (mem_union_right _ (mem_image.mpr ⟨v-a,hin _ h,by simp⟩))

abbrev Syn (r : ℕ) := Bool × Vec r
def key (z : Word n) : Syn r := (C.t z,C.s z)

lemma translate (U : Finset (Fin n)) (hu : U.card < d) (b b' : Syn r) :
    ∃ e : Equiv.Perm (Word n), (∀ z i, i ∈ U → e z i = z i) ∧
      ∀ z, C.key z = b ↔ C.key (e z) = b' := by
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card (hu.trans_eq C.size.symm)
  obtain ⟨a,c,ha,hc,he⟩ := C.free_pair U hu (b'.2-b.2)
  let e := (bitFlip (C.x a)).trans (bitFlip (C.x c))
  have he' (z : Word n) : C.s (e z) = b'.2 ↔ C.s z = b.2 := by
    simp only [e,Equiv.trans_apply,s_flip,add_assoc,he]
    constructor
    · intro h
      have hh : C.s z + (b'.2-b.2) = b.2 + (b'.2-b.2) := by rw [h]; abel
      exact add_right_cancel hh
    · intro h; rw [h]; abel
  have ht (z : Word n) : C.t (e z) = C.t z := by simp [e,t_flip,C.separate]
  have eq (z : Word n) (j : Fin n) (hj : j ∈ U) : e z j = z j := by
    simp only [e,Equiv.trans_apply,bitFlip_ne _ (ne_of_mem_of_not_mem hj hc),
      bitFlip_ne _ (ne_of_mem_of_not_mem hj ha)]
  by_cases h : b.1 = b'.1
  · refine ⟨e,eq,fun z => ?_⟩
    simp [key,Prod.ext_iff,he',ht,h]
  · refine ⟨(bitFlip i).trans e, ?_, ?_⟩
    · intro z j hj; rw [Equiv.trans_apply,eq _ _ hj, bitFlip_ne _ (ne_of_mem_of_not_mem hj hi')]
    · intro z
      simp only [key, Prod.ext_iff, Equiv.trans_apply,ht,he',t_flip, hi, s_flip_mem C z i hi,
        ite_true]
      have hh : (C.t z = b.1 ↔ (!C.t z) = b'.1) := by
        revert h
        generalize b.1 = t
        generalize b'.1 = t'
        cases t <;> cases t' <;> cases C.t z <;> simp
      rw [hh]

def rho (b : Syn r) (z : Word n) : ℝ :=
  if C.key z = b then Fintype.card (Syn r) else 0

lemma rho_nn (b : Syn r) (z : Word n) : 0 ≤ C.rho b z := by
  unfold rho; split <;> positivity

lemma narrow (U : Finset (Fin n)) (hu : U.card < d) (f : Word n → ℝ)
    (hf : ∀ z z', (∀ i ∈ U, z i = z' i) → f z = f z') (b : Syn r) :
    (𝔼 z, C.rho b z * f z) = 𝔼 z, f z := by
  have he (b' : Syn r) : (𝔼 z, C.rho b z * f z) = 𝔼 z, C.rho b' z * f z := by
    obtain ⟨e,he,hb⟩ := C.translate U hu b b'
    apply Fintype.expect_equiv e
    intro z
    unfold rho
    simp only [hf _ _ (he z), ← hb]
  have hg (z : Word n) : (𝔼 b, C.rho b z) = 1 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [rho]
  calc
    _ = 𝔼 b' : Syn r, 𝔼 z, C.rho b' z * f z := by simp_rw [← he,Fintype.expect_const]
    _ = _ := by rw [expect_comm]; simp only [← expect_mul,hg,one_mul]

lemma rho_mean (hd : 0 < d) (b : Syn r) : (𝔼 z, C.rho b z) = 1 := by
  simpa using C.narrow ∅ (by simpa) (fun _ => 1) (by intros; rfl) b

lemma rho_chi (b : Syn r) (U : Finset (Fin n)) (hp : 0 < U.card) (hu : U.card < d) :
    (𝔼 z, C.rho b z * chi U z) = 0 := by
  rw [C.narrow U hu, chi_mean _ hp]
  exact fun z z' h => prod_congr rfl (fun i hi => by rw [h i hi])

def rel (p : Vec r → Row l) (z : Word n) (u : Answer l) : ℝ :=
  loss (C.t z) (p (C.s z)) u

lemma rho_rel (p : Vec r → Row l) (b : Syn r) (z : Word n) (u : Answer l) :
    C.rho b z * C.rel p z u = C.rho b z * loss b.1 (p b.2) u := by
  by_cases h : C.key z = b
  · subst b; rfl
  · simp [rho,h]
end Code
end PartitionGap
