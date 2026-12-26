import PCProof.PCLayers

/-!
# Independent witnesses in each layer

A nonzero top difference on a coordinate set T and dependence only on
T give a pivot against every other support of the same size. We extend
to supersets by fixing the extra variables to zero. This keeps the top
difference unchanged and loses one local test per added variable.
-/

namespace PCAll
open Finset
open scoped Classical
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
variable {L D r : ℕ} {A : Set (Term I)} {H : Set (I → Bool)}

def Depends (S : Finset I) (f : (I → Bool) → K) : Prop :=
  ∀ z w, (∀ i ∈ S, z i = w i) → f z = f w

def outer (S : Finset I) : Term I := (Sᶜ,fun _ => false)

private def toggle (i : I) (z : I → Bool) : I → Bool :=
  Function.update z i (!z i)

private theorem parity_toggle (i : I) (z : I → Bool) :
    parityWeight K (toggle i z) = - parityWeight K z := by
  let b := fun (u : I → Bool) j => if u j = false then (-1:K) else 1
  have h (u : I → Bool) : parityWeight K u = ∏ j, b u j := by
    simp only [parityWeight,b,← prod_filter,prod_const]
  rw [h,h,← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ (b z) (mem_univ i)]
  have e : (∏ j ∈ univ.erase i, b (toggle i z) j) = ∏ j ∈ univ.erase i, b z j := by
    apply prod_congr rfl
    intro j hj
    simp [b,toggle,Function.update_of_ne (mem_erase.mp hj).1]
  rw [e]
  cases hz : z i <;> simp [b,toggle,hz]

/-- A free coordinate outside the support cancels the entire alternating
sum. Distinct points are paired, so this also works over fields of
characteristic two. -/
theorem missing {f : (I → Bool) → K} {S : Finset I} {i : I} {p : Term I}
    (hf : Depends S f) (hs : i ∉ S) (hp : i ∉ p.1) :
    difference f p = 0 := by
  rw [difference_eq]
  apply sum_ninvolution (toggle i)
  · intro z
    have he : f (toggle i z) = f z := hf _ _ (fun j hj =>
      Function.update_of_ne (show j ≠ i from fun h => hs (h ▸ hj)) _ _)
    have fit : Fits p (toggle i z) ↔ Fits p z := by
      unfold Fits
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      rw [toggle,Function.update_of_ne (show j ≠ i from fun h => hp (h ▸ hj))]
    rw [fit,he,parity_toggle]
    split <;> simp
  · intro z _ h
    have := congrFun h i
    simp [toggle] at this
  · simp
  · intro z
    simp [toggle]

omit [DecidableEq I] in
theorem difference_linear (f : (I → Bool) → K) (p : Term I) :
    difference f p = test (ind K p) f := by
  change (∑ z, ind K p z * (parityWeight K z * f z)) =
    ∑ z, f z * (parityWeight K z * ind K p z)
  apply sum_congr rfl
  intro z _
  ring

/-- Equal-size supports with a nonzero top difference are independent. -/
theorem independent {J : Type} [Fintype J] (sets : J → Finset I)
    (inj : Function.Injective sets) (size : ∀ j, (sets j).card = L)
    (f : J → (I → Bool) → K)
    (dep : ∀ j, Depends (sets j) (f j))
    (top : ∀ j, difference (f j) (outer (sets j)) ≠ 0) :
    LinearIndependent K f := by
  rw [Fintype.linearIndependent_iff]
  intro c h j
  let lin := test (ind K (outer (sets j)))
  have he := congrArg lin h
  rw [map_sum,map_zero,sum_eq_single j] at he
  · rw [map_smul,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (by
      unfold lin
      rw [← difference_linear]
      exact top j)
  · intro k _ hne
    have hn : ¬ sets j ⊆ sets k := by
      intro hsub
      exact hne (inj (eq_of_subset_of_card_le hsub (by rw [size,size])).symm)
    obtain ⟨i,hi,hk⟩ := not_subset.mp hn
    rw [map_smul]
    unfold lin
    rw [← difference_linear,missing (dep k) hk (by simpa [outer] using hi),smul_zero]
  · simp

structure Generator (A : Set (Term I)) (H : Set (I → Bool)) (D r : ℕ)
    (S : Finset I) (f : (I → Bool) → K) : Prop where
  dep : Depends S f
  top : difference f (outer S) ≠ 0
  support : ∀ z, f z ≠ 0 → z ∉ H → ∃ p ∈ A, Fits p z
  low : LocalZeros (Fintype.card I - S.card + D - r) A f

private def zeros (S : Finset I) : Term I := (S,fun _ => false)

private theorem join {S T : Finset I} (hs : S ⊆ T) :
    ind K (zeros (T \ S)) * ind K (outer T) = ind K (outer S) := by
  have he : (T \ S) ∪ Tᶜ = Sᶜ := by
    ext i
    simp only [mem_union,mem_sdiff,mem_compl]
    by_cases h : i ∈ T
    · simp [h]
    · simp [h,show i ∉ S from fun h' => h (hs h')]
  funext z
  simp only [Pi.mul_apply,ind,zeros,outer,PCL.cube]
  simp only [← he,forall_mem_union]
  split_ifs <;> simp_all

/-- Extension to arbitrary supersets, with precisely the lost local tests. -/
theorem Generator.extend {S T : Finset I} {f : (I → Bool) → K}
    (h : Generator A H D r S f) (hs : S ⊆ T) (hd : r ≤ D) :
    Generator A H D r T (f * ind K (zeros (T \ S))) := by
  constructor
  · intro z w he
    rw [Pi.mul_apply,Pi.mul_apply,h.dep z w (fun i hi => he i (hs hi))]
    have hz : (∀ i ∈ T \ S, z i = false) ↔ ∀ i ∈ T \ S, w i = false := by
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      rw [he i (mem_sdiff.mp hi).1]
    simp only [ind,zeros,PCL.cube,hz]
    split_ifs <;> simp_all
  · rw [difference,test_mul,join hs]
    exact h.top
  · intro z he
    exact h.support z (fun hz => he (by simp [hz]))
  · intro p hp b hb hb'
    rw [difference,test_mul]
    apply LinearMap.mem_ker.mp (localZeros_iff.mp h.low _)
    apply intersection_in_span hp hb
    simp only [zeros,card_sdiff_of_subset hs]
    have ht := card_le_univ T
    have hst := card_le_card hs
    omega

omit [DecidableEq I] in
private theorem vanish_span {J : Type} (f : J → (I → Bool) → K)
    (p : Term I) (h : ∀ j, difference (f j) p = 0) :
    ∀ g ∈ Submodule.span K (Set.range f), difference g p = 0 := by
  simp_rw [difference_linear] at h ⊢
  have he : Submodule.span K (Set.range f) ≤ LinearMap.ker (test (ind K p)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (h j)
  exact fun _ hg => LinearMap.mem_ker.mp (he hg)

/-- For each layer the space has precisely one basis vector per support
and all the properties needed by `sample_dimension`. -/
theorem exists_layer (event : Finset (Finset I)) (hd : r ≤ D)
    (hw : ∀ T ∈ event, ∃ S, S ⊆ T ∧ ∃ f : (I → Bool) → K, Generator A H D r S f) (L : ℕ) :
    ∃ V : Submodule K ((I → Bool) → K),
      (event.filter (fun S => S.card = L)).card = Module.finrank K V ∧
      (∀ f ∈ V, ∀ z, f z ≠ 0 → z ∉ H → ∃ p ∈ A, Fits p z) ∧
      (∀ f ∈ V, ∀ p : Term I, p.1.card + L < Fintype.card I → difference f p = 0) ∧
      (∀ f ∈ V, LocalZeros (Fintype.card I - L + D - r) A f) := by
  let B := event.filter (fun S => S.card = L)
  have hsize : ∀ T : B, T.val.card = L := fun T => (mem_filter.mp T.property).2
  have h : ∀ T : B, ∃ f : (I → Bool) → K, Generator A H D r T.val f := by
    intro T
    obtain ⟨S,hs,f,hf⟩ := hw T.val (mem_filter.mp T.property).1
    exact ⟨_,hf.extend hs hd⟩
  choose f hf using h
  refine ⟨Submodule.span K (Set.range f),?_,?_,?_,?_⟩
  · have hi := independent (fun T : B => T.val) Subtype.val_injective hsize f
      (fun T => (hf T).dep) (fun T => (hf T).top)
    rw [finrank_span_eq_card hi,Fintype.card_coe]
  · intro g hg z hz hH
    by_contra bad
    apply hz
    refine Submodule.span_induction (p := fun v _ => v z = 0) ?_ rfl ?_ ?_ hg
    · rintro _ ⟨T,rfl⟩
      by_contra hn
      exact bad ((hf T).support z hn hH)
    · intro a b _ _ ha hb
      simp [ha,hb]
    · intro c a _ ha
      simp [ha]
  · intro g hg p hp
    apply vanish_span f p _ g hg
    intro T
    have hlt := show (p.1 ∪ T.val).card < (univ : Finset I).card from
      (card_union_le _ _).trans_lt (by rw [hsize,card_univ]; exact hp)
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hlt
    rw [mem_union,not_or] at hi
    exact missing (hf T).dep hi.2 hi.1
  · intro g hg p hp q hq hs
    apply vanish_span f q _ g hg
    intro T
    apply (hf T).low p hp q hq
    rwa [hsize]

/-- The probability estimate for the upward closure of a collection
of witness supports. A single generator for some subset of each member
suffices. -/
theorem witness_mass (event : Finset (Finset I)) (hd : 2*r ≤ D)
    (width : ∀ p ∈ A, p.1.card ≤ r)
    (hw : ∀ T ∈ event, ∃ S, S ⊆ T ∧ ∃ f : (I → Bool) → K, Generator A H D r S f) :
    (∑ S ∈ event, layerWeight (Fintype.card I) S.card) ≤
      2 * ((1/2 : ℝ)^(D - 2*r + 1) + H.ncard / (2:ℝ)^(Fintype.card I)) := by
  choose V h using exists_layer event (show r ≤ D by omega) hw
  exact layer_mass H A event V hd width (fun L _ => (h L).1.le)
    (fun L _ => (h L).2.1) (fun L _ => (h L).2.2.1) (fun L _ => (h L).2.2.2)

/-- Final charge of the read-set failures. The marginal of J is the
one-third law. For each bad read set, conditional on that read set,
its support is included in J with probability at least 8^(-r). -/
theorem bad_read_estimate {X : Type} [Fintype X] (p : X → Finset I → ℝ)
    (bad : Finset X)
    (hp : ∀ x S, 0 ≤ p x S)
    (law : ∀ S, ∑ x, p x S = layerWeight (Fintype.card I) S.card)
    (hd : 2*r ≤ D) (width : ∀ a ∈ A, a.1.card ≤ r)
    (witness : ∀ x ∈ bad, ∃ U : Finset I,
      (∃ f : (I → Bool) → K, Generator A H D r U f) ∧
      (∑ S, p x S) ≤ (8:ℝ)^r * ∑ S ∈ univ.filter (fun S => U ⊆ S), p x S) :
    (∑ x ∈ bad, ∑ S, p x S) ≤ (8:ℝ)^r *
      (2 * ((1/2 : ℝ)^(D - 2*r + 1) + H.ncard / (2:ℝ)^(Fintype.card I))) := by
  let event := univ.filter (fun T : Finset I =>
    ∃ U, U ⊆ T ∧ ∃ f : (I → Bool) → K, Generator A H D r U f)
  have h := witness_mass (K := K) (H := H) event hd width
    (fun T hT => (mem_filter.mp hT).2)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (8:ℝ)^r))
  apply charge_bad p event bad hp law
  intro x hx
  obtain ⟨U,hU,hpU⟩ := witness x hx
  exact ⟨U,fun T hT => mem_filter.mpr ⟨mem_univ T,U,hT,hU⟩,hpU⟩

end
end PCAll
