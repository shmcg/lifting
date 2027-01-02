module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! The span of translated windows contains a geometric progression or the profile has a central period. -/

@[expose] public section

namespace PHCC

open Polynomial

/-- If an injective shift has no eigenvalue outside {0,1}, then the characteristic
polynomial divides X^(p^a) - 1 as soon as p^a reaches the dimension. -/
theorem eigen_or_period {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (p a : ℕ) [Fact p.Prime] [CharP K p]
    (T : Module.End K V) (hinj : Function.Injective T)
    (hdim : Module.finrank K V ≤ p ^ a) :
    (∃ c : K, c ≠ 0 ∧ c ≠ 1 ∧ ∃ v : V, v ≠ 0 ∧ T v = c • v) ∨ T ^ (p ^ a) = 1 := by
  apply or_iff_not_imp_left.mpr
  intro h
  have hroot : ∀ c ∈ T.charpoly.roots, c = (1 : K) := by
    intro c hc
    have hev := (T.hasEigenvalue_iff_isRoot_charpoly c).mpr
      ((mem_roots T.charpoly_monic.ne_zero).mp hc)
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    have hne : c ≠ 0 := by
      intro hc0
      apply hv.2
      apply hinj
      rw [hv.apply_eq_smul, hc0, zero_smul, map_zero]
    by_contra hc1
    exact h ⟨c, hne, hc1, v, hv.2, hv.apply_eq_smul⟩
  have hp : T.charpoly = (X - 1) ^ Module.finrank K V := by
    have hsplit := IsAlgClosed.splits T.charpoly
    have hm : T.charpoly.roots.map (fun c => X - C c) =
        T.charpoly.roots.map (Function.const K (X - 1)) := by
      apply Multiset.map_congr rfl
      intro c hc
      simp [hroot c hc]
    calc
      _ = _ := hsplit.eq_prod_roots_of_monic T.charpoly_monic
      _ = _ := by rw [hm, Multiset.map_const, Multiset.prod_replicate,
        ← hsplit.natDegree_eq_card_roots, T.charpoly_natDegree]
  have hnil : (T - 1) ^ Module.finrank K V = 0 := by
    have hch := T.aeval_self_charpoly
    rw [hp, map_pow, map_sub, aeval_X, map_one] at hch
    exact hch
  have hpow := pow_eq_zero_of_le hdim hnil
  have hfr := congrArg (aeval T) (sub_pow_char_pow (p := p) (X : K[X]) 1 a)
  rw [one_pow, map_pow, map_sub, aeval_X, map_one, map_sub, map_pow, aeval_X, map_one] at hfr
  exact sub_eq_zero.mp (hfr.symm.trans hpow)

end PHCC

namespace PHCC

/-- A sequence in the span of length-L windows is a linear combination
of at most L original windows, even if the set of windows is infinite. -/
theorem compression {K : Type*} [Field K] {L : ℕ} (U : Set (Fin L → K))
    (x : Fin L → K) (hx : x ∈ Submodule.span K U) :
    ∃ (r : ℕ) (v : Fin r → Fin L → K) (c : Fin r → K),
      r ≤ L ∧ (∀ i, v i ∈ U) ∧ ∑ i, c i • v i = x := by
  classical
  obtain ⟨B, hBU, hspan, hli⟩ := exists_linearIndependent K U
  let _ : Fintype B := hli.setFinite.fintype
  let e := (Fintype.equivFin B).symm
  let v : Fin (Fintype.card B) → Fin L → K := fun i => (e i).val
  have hr : Set.range v = B := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hy
      obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hx' : x ∈ Submodule.span K (Set.range v) := by
    rwa [hr, hspan]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx'
  refine ⟨Fintype.card B, v, c, ?_, fun i => hBU (e i).property, hc⟩
  simpa using hli.fintype_card_le_finrank

end PHCC

/-!
The finite-window argument. F may be an arbitrary field-valued sequence.
The endpoints lo, hi are endpoints of the interval of starts, both included.
-/
noncomputable section
open Module Submodule Set
namespace PHCC
variable {K : Type*} [Field K] {k : ℕ}

def step (x y : Fin (k+1) → K) : Prop :=
  ∀ i : Fin k, y i.castSucc = x i.succ

def win (F : ℕ → K) (k d j : ℕ) : Fin (k+1) → K := fun i => F (j + d * i.val)

def rows (F : ℕ → K) (k d lo hi : ℕ) : Set (Fin (k+1) → K) :=
  {v | ∃ j, lo ≤ j ∧ j ≤ hi ∧ v = win F k d j}

def geom (k : ℕ) (c : K) : Fin (k+1) → K := fun i => c ^ i.val

omit [Field K] in
theorem win_step (F : ℕ → K) (k d j : ℕ) :
    step (win F k d j) (win F k d (j+d)) := by
  intro i
  simp only [win, Fin.val_castSucc, Fin.val_succ, Nat.mul_succ]
  congr 1
  omega

theorem lift_step {U : Set (Fin (k+1) → K)} {V : Submodule K (Fin (k+1) → K)}
    (b : Bool)
    (h : ∀ x ∈ U, ∃ y ∈ V, if b then step x y else step y x) :
    ∀ x ∈ span K U, ∃ y ∈ V, if b then step x y else step y x := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem _ hx => exact h _ hx
  | zero => exact ⟨0, V.zero_mem, by cases b <;> simp [step]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,eu⟩ := hx
    obtain ⟨v,hv,ev⟩ := hy
    refine ⟨u+v,V.add_mem hu hv,?_⟩
    cases b <;> simp [step] at eu ev ⊢ <;> intro i <;> rw [eu i,ev i]
  | smul a x _ hx =>
    obtain ⟨u,hu,eu⟩ := hx
    refine ⟨a • u,V.smul_mem a hu,?_⟩
    cases b <;> simp [step] at eu ⊢ <;> intro i <;> simp [eu i]

/-- If a vector is free in the last coordinate, one can prescribe successively
longer suffixes. This proves uniqueness in any proper subspace. -/
theorem all_of_free (V : Submodule K (Fin (k+1) → K))
    (hf : ∀ x ∈ V, ∃ y ∈ V, step x y)
    (e : Fin (k+1) → K) (he : e ∈ V)
    (hzero : ∀ i : Fin k, e i.castSucc = 0) (hne : e (Fin.last k) ≠ 0) :
    ∀ z, z ∈ V := by
  have aux : ∀ m : ℕ, ∀ z : Fin (k+1) → K, ∃ x ∈ V,
      ∀ i : Fin (k+1), k < i.val + m → x i = z i := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0,V.zero_mem,by intros; omega⟩
    | succ m ih =>
      intro z
      obtain ⟨x,hx,h⟩ := ih (fun i => z ⟨i.val-1,by omega⟩)
      obtain ⟨y,hy,hs⟩ := hf x hx
      let a := (z (Fin.last k) - y (Fin.last k)) / e (Fin.last k)
      refine ⟨y+a • e,V.add_mem hy (V.smul_mem a he),?_⟩
      intro i hi
      by_cases hi' : i.val = k
      · have h' : i = Fin.last k := Fin.ext hi'
        rw [h',Pi.add_apply, Pi.smul_apply,smul_eq_mul]
        dsimp [a]
        rw [div_mul_cancel₀ _ hne, add_sub_cancel]
      · let j : Fin k := ⟨i.val,by omega⟩
        have heq : i = j.castSucc := rfl
        rw [heq, Pi.add_apply, Pi.smul_apply, hzero j, smul_zero, add_zero, hs j]
        exact h j.succ (by simp [j]; omega)
  intro z
  obtain ⟨x,hx,h⟩ := aux (k+1) z
  rwa [← show x = z from funext fun i => h i (by omega)]

theorem shiftEnd (V : Submodule K (Fin (k+1) → K))
    (hf : ∀ x ∈ V, ∃ y ∈ V, step x y)
    (hb : ∀ y ∈ V, ∃ x ∈ V, step x y)
    (hp : ¬ ∀ x, x ∈ V) :
    ∃ T : Module.End K V, Function.Injective T ∧
      ∀ x y : V, step x.val y.val ↔ T x = y := by
  have unique : ∀ (x y z : V), step x.val y.val → step x.val z.val → y = z := by
    intro x y z hy hz
    have hz' : ∀ i : Fin k, (y.val - z.val) i.castSucc = 0 := by
      intro i; rw [Pi.sub_apply, hy i, hz i, sub_self]
    have he : (y.val - z.val) (Fin.last k) = 0 := by
      by_contra h
      exact hp (all_of_free V hf _ (V.sub_mem y.property z.property) hz' h)
    apply Subtype.ext
    funext i
    by_cases hi : i.val = k
    · have heq : i = Fin.last k := Fin.ext hi
      rw [heq]; exact sub_eq_zero.mp he
    · exact sub_eq_zero.mp (hz' ⟨i.val, by omega⟩)
  let f : V → V := fun x =>
    ⟨(hf _ x.property).choose, (hf _ x.property).choose_spec.1⟩
  have h : ∀ x : V, step x.val (f x).val := fun x => (hf _ x.property).choose_spec.2
  let T : Module.End K V :=
    { toFun := f
      map_add' := by
        intro x y
        apply unique _ _ _ (h (x+y))
        intro i
        change (f x).val i.castSucc + (f y).val i.castSucc = x.val i.succ + y.val i.succ
        rw [h x i,h y i]
      map_smul' := by
        intro a x
        apply unique _ _ _ (h (a • x))
        intro i
        change a • (f x).val i.castSucc = a • x.val i.succ
        rw [h x i] }
  refine ⟨T, LinearMap.injective_iff_surjective.mpr ?_, ?_⟩
  · intro y
    obtain ⟨x,hx,he⟩ := hb _ y.property
    exact ⟨⟨x,hx⟩,unique ⟨x,hx⟩ _ _ (h _) he⟩
  · intro x y
    exact ⟨fun e => unique _ _ _ (h x) e,fun e => e ▸ (show step x.val (T x).val from h x)⟩

/-- A space with both predecessor and successor extensions contains a nontrivial
geometric progression, or its shift has order dividing the chosen prime power. -/
theorem stable_space (V : Submodule K (Fin (k+1) → K))
    (hf : ∀ x ∈ V, ∃ y ∈ V, step x y)
    (hb : ∀ y ∈ V, ∃ x ∈ V, step x y)
    (p a : ℕ) [Fact p.Prime] [CharP K p] [IsAlgClosed K] (hdim : k+1 ≤ p^a) :
    (∃ c : K, c ≠ 0 ∧ c ≠ 1 ∧ geom k c ∈ V) ∨
      ∃ T : Module.End K V, T ^ (p ^ a) = 1 ∧ ∀ x y : V, step x.val y.val ↔ T x = y := by
  classical
  by_cases hall : ∀ x, x ∈ V
  · obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
    simp at hc
    exact Or.inl ⟨c,hc.1,hc.2,hall _⟩
  obtain ⟨T,hinj,hs⟩ := shiftEnd V hf hb hall
  have hrank : Module.finrank K V ≤ p ^ a := by
    apply V.finrank_le.trans
    simpa [Module.finrank_pi] using hdim
  rcases eigen_or_period p a T hinj hrank with ⟨c,hc,hc1,v,hv,hev⟩ | hper
  · left
    refine ⟨c,hc,hc1,?_⟩
    have hr := (hs v (c • v)).mpr hev
    have he : ∀ i : Fin (k+1), v.val i = v.val 0 * c ^ i.val := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have hh : c * v.val i.castSucc = v.val i.succ := hr i
        rw [← hh, ih, Fin.val_succ, Fin.val_castSucc, pow_succ]
        ring
    have h0 : v.val 0 ≠ 0 := by
      intro hz
      apply hv
      apply Subtype.ext
      funext i
      rw [he i, hz, zero_mul]
      rfl
    have hg : geom k c = (v.val 0)⁻¹ • v.val := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, he i, inv_mul_cancel_left₀ h0]
      rfl
    rw [hg]
    exact V.smul_mem _ v.property
  · exact Or.inr ⟨T,hper,hs⟩

end PHCC
end

noncomputable section
open Module Submodule Set
namespace PHCC
variable {K : Type*} [Field K]

/-- A descending sequence of subspaces of a length-L word space
has a stationary step among the first L+1 steps. -/
theorem stationary {L : ℕ} (V : ℕ → Submodule K (Fin L → K))
    (h : ∀ i, V (i+1) ≤ V i) : ∃ i ≤ L, V (i+1) = V i := by
  by_contra! hn
  have aux : ∀ i, i ≤ L+1 → finrank K (V i) + i ≤ L := by
    intro i
    induction i with
    | zero => intro; simpa using (V 0).finrank_le
    | succ i ih =>
      intro hi
      have hlt : finrank K (V (i+1)) < finrank K (V i) := by
        by_contra! hh
        exact hn i (by omega) (Submodule.eq_of_le_of_finrank_le (h i) hh)
      have := ih (by omega)
      omega
  have := aux (L+1) le_rfl
  omega

/-- The shift lemma. Window length L = k+1. One may choose ANY p^a ≥ L.
The initial interval of starts is [lo,hi]. The period holds after deleting
d*L starts on each side. -/
theorem window_alternative [IsAlgClosed K] (F : ℕ → K) (k d lo hi p a : ℕ)
    [Fact p.Prime] [CharP K p] (hdim : k+1 ≤ p^a) :
    (∃ (c : K) (r : ℕ) (j : Fin r → ℕ) (b : Fin r → K),
      c ≠ 0 ∧ c ≠ 1 ∧ r ≤ k+1 ∧ (∀ i, lo ≤ j i ∧ j i ≤ hi) ∧
      ∀ t : Fin (k+1), ∑ i, b i * F (j i + d*t.val) = c^t.val) ∨
    (∀ j, lo + d*(k+1) ≤ j → j + d*p^a + d*(k+1) ≤ hi → F j = F (j+d*p^a)) := by
  classical
  let U := fun h : ℕ => {v | ∃ j, lo + d*h ≤ j ∧ j + d*h ≤ hi ∧ v = win F k d j}
  let V := fun h => span K (U h)
  have dec : ∀ h, V (h+1) ≤ V h := by
    intro h
    apply span_mono
    rintro _ ⟨j,hj,hj',rfl⟩
    rw [Nat.mul_succ] at hj hj'
    exact ⟨j,by omega,by omega,rfl⟩
  obtain ⟨h,hh,he⟩ := stationary V dec
  have mem : ∀ i, lo+d*h ≤ i → i+d*h ≤ hi → win F k d i ∈ V h :=
    fun i hl hr => subset_span (show win F k d i ∈ U h from ⟨i,hl,hr,rfl⟩)
  have succs : ∀ x ∈ V h, ∃ y ∈ V h, step x y := by
    intro x hx
    rw [← he] at hx
    refine lift_step (U := U (h+1)) (V := V h) true ?_ x hx
    rintro _ ⟨j,hl,hr,rfl⟩
    rw [Nat.mul_succ] at hl hr
    exact ⟨_,mem (j+d) (by omega) (by omega),win_step F k d j⟩
  have preds : ∀ y ∈ V h, ∃ x ∈ V h, step x y := by
    intro x hx
    rw [← he] at hx
    refine lift_step (U := U (h+1)) (V := V h) false ?_ x hx
    rintro _ ⟨j,hl,hr,rfl⟩
    rw [Nat.mul_succ] at hl hr
    refine ⟨_,mem (j-d) (by omega) (by omega),?_⟩
    have ht := win_step F k d (j-d)
    rwa [Nat.sub_add_cancel (show d ≤ j by omega)] at ht
  rcases stable_space (V h) succs preds p a hdim with ⟨c,h0,h1,hc⟩ | ⟨T,hT,ht⟩
  · left
    obtain ⟨r,v,b,hr,hv,hb⟩ := compression (U h) _ hc
    change ∀ i, ∃ j, lo+d*h ≤ j ∧ j+d*h ≤ hi ∧ v i = win F k d j at hv
    choose j hj using hv
    refine ⟨c,r,j,b,h0,h1,hr,?_,?_⟩
    · intro i
      obtain ⟨h₁,h₂,_⟩ := hj i
      omega
    · intro t
      have hval := congrFun hb t
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,geom] at hval
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hval
      rw [(hj i).2.2]; rfl
  · right
    intro j hl hr
    have hle := Nat.mul_le_mul_left d hh
    let x : V h := ⟨_,mem j (by omega) (by omega)⟩
    have iter : ∀ n, n ≤ p^a → ((T^n) x).val = win F k d (j+d*n) := by
      intro n
      induction n with
      | zero => intro; simp [x]
      | succ n ih =>
        intro hn
        have hdn := Nat.mul_le_mul_left d hn
        let y : V h := ⟨_,mem (j+d*(n+1)) (by omega) (by omega)⟩
        rw [pow_succ',mul_apply_eq_comp]
        apply congrArg Subtype.val (show T ((T^n) x) = y from ?_)
        apply (ht _ _).mp
        rw [ih (by omega)]
        change step _ (win F k d (j+d*(n+1)))
        rw [Nat.mul_succ,← Nat.add_assoc]
        exact win_step _ _ _ _
    have hw := iter (p^a) le_rfl
    rw [hT,one_apply_eq_self] at hw
    simpa [win,x] using congrFun hw 0
end PHCC
end
