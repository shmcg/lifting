import PCProof.PCMarginal
import PCProof.PCHoleMass
import PCProof.PCRequests
import PCProof.PCRecouple

/-!
# The reduction to two distributional statements

The sampler knows only the row and address sets. Entropy contraction
concerns one set of physical tables at a time. Neither assumption mentions
a DAG, a logical relation, a polynomial or a field.
-/

namespace PCAll
open PCL Finset Pruning
open scoped Classical
noncomputable section
variable {I Q X Z : Type} [Fintype I] [Fintype Q] [Nonempty Q] [Fintype X]
  [DecidableEq I] [DecidableEq Q] {s t : ℕ} {R : (I → Bool) → Z → Prop}

omit [Nonempty Q] in
theorem one_side (K : Type) [Field K] (M : Sampler I Q X)
    (F : ∀ A : Set (Table I Q), Erase.Cover A (16*t))
    (B : Fin s → Set (Table I Q)) (root : Fin s) (u w : Fin s → Fin s)
    (hs : s ≤ 2^t) (full : B root = Set.univ)
    (earlier : ∀ v, u v < v → w v < v) (j : Request s) :
    (∑ x, if check K (8*(16*t)) (lists B (cutsOf F) (M.mask x)) root u w
      (fun i => M.side.active x i = true) (M.side.addr x) j then (0:ℝ)
      else M.side.p x) ≤ error t := by
  apply M.estimate hs B F
  intro P
  obtain ⟨L,N,hl,hn,holes,transfer⟩ :=
    request_terms K (8*(16*t)) B (cutsOf F) P root u w full earlier j
  let parents := restrictTerm P '' L
  let children := restrictTerm P '' N
  let bad := univ.filter (fun T : Finset P =>
    ∃ p ∈ parents, ind K (cut T p) ∉ spanTerms K (8*(16*t)) (cut T '' children))
  refine ⟨bad,?_,?_⟩
  · intro x hx fail
    rw [hx] at fail
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra! good
    exact fail (transfer _ _ good)
  · have hm := hole_mass P L N (exceptions B (cutsOf F))
      (fun p h => (hl p h).2) (fun p h => (hn p h).2) holes
    have h := cover_with_holes K parents children (M.joint P) (M.nn P) (M.law P)
      (fun T U => M.charge P T U (16*t)) (D := 8*(16*t)) (by omega)
      (restrictTerm_image_width P (fun p h => (hl p h).1))
      (restrictTerm_image_width P (fun p h => (hn p h).1))
    refine h.trans ?_
    rw [show 8*(16*t) - 2*(16*t) = 6*(16*t) by omega]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm)
      (by norm_num)) (by positivity)

theorem pc_of_sampler_and_covers {m : ℕ} [Nonempty (Fin m)]
    (K : Type) [Field K] (M : Sampler I (Fin m) X)
    (P : Index (Fin (2*m*2^m)) R s)
    (F : ∀ A : Set (Table I (Fin m)), Erase.Cover A (16*logSize s)) :
    PolynomialCalculus K R (256 * logSize s) 1 := by
  obtain ⟨E⟩ := edgesExist P
  have earlier (v) (h : E.first v < v) : E.second v < v := by
    rcases E.step v with ⟨he,_⟩|⟨_,hw,_⟩
    · exact (h.ne he).elim
    exact hw
  have hs : s ≤ 2^logSize s :=
    le_trans (by omega : s ≤ 2*s) (Nat.le_pow_clog (by decide : 1 < 2) (2*s))
  apply pc_of_per_request m P E
  apply Coupling.perRequest M.side M.side K P E (encoding m)
    (fun x t a => lists (restrictIndex P (encoding m) (Coupling.fixed t a)).A (cutsOf F) (M.mask x))
    (fun x t a => lists (restrictIndex P (encoding m) (Coupling.fixed t a)).B (cutsOf F) (M.mask x))
    (fun x _ _ => M.used x) (fun x _ _ => M.used x)
  · intro t a j
    let D := restrictIndex P (encoding m) (Coupling.fixed t a)
    exact one_side K M F D.A P.root E.first E.second hs D.rootA earlier j
  · intro t a j
    let D := restrictIndex P (encoding m) (Coupling.fixed t a)
    exact one_side K M F D.B P.root E.first E.second hs D.rootB earlier j

theorem pc_of_sampler_and_contraction {m : ℕ} [Nonempty (Fin m)]
    (K : Type) [Field K] (M : Sampler I (Fin m) X)
    (P : Index (Fin (2*m*2^m)) R s)
    (contract : ∀ A : Set (Table I (Fin m)),
      Removal.Packing.Contracts Erase.left Erase.right (Erase.edge A (16*logSize s))) :
    PolynomialCalculus K R (256 * logSize s) 1 := by
  have hr : 16 ≤ 16*logSize s := by
    have hs : 0 < s := (Nat.zero_le _).trans_lt P.root.isLt
    have h : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) (2*s)
    by_cases ht : logSize s = 0
    · rw [ht, pow_zero] at h
      omega
    omega
  exact pc_of_sampler_and_covers K M P
    (fun A => Classical.choice (Erase.small_cover A hr (contract A)))

end
end PCAll
