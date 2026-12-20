/-
The block argument here follows Nisan–Szegedy and Midrijanis, using Samuel
Schlesinger's formalizations in CSLib-frontier. The span induction is adapted
from his Symmetrization.lean (Copyright (c) 2026 Samuel Schlesinger, Apache 2.0).
We use a Bernoulli average and the endpoint derivative to keep the constant 2.
-/
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.BooleanAnalysis.MaximalSupport
import CslibFrontier.Foundations.BooleanAnalysis.RestrictionDegree

namespace RR
open Cslib Cslib.BitString Finset Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- A monomial averages to a pure power under independent sampling. -/
private theorem averageMonomial (S : Finset ι) (t : ℝ) :
    bernoulliAverage t (BitString.monomial ℝ S) = t ^ #S := by
  let g : ι → Bool → ℝ := fun i b => if i ∈ S then bitVal ℝ b else 1
  have he : BitString.monomial ℝ S = fun x => ∏ i, g i (x i) := by
    funext x
    exact (Fintype.prod_ite_mem S (fun i => bitVal ℝ (x i))).symm
  rw [he, bernoulliAverage_prod t g]
  calc
    _ = ∏ i, (if i ∈ S then t else 1) := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [g, hi]
    _ = _ := by rw [Fintype.prod_ite_mem S (fun _ => t)]; simp

private theorem derivativeMonomial (S : Finset ι) :
    (Polynomial.derivative (X ^ #S : ℝ[X])).eval 0 =
      ∑ i : ι, (BitString.monomial ℝ S (fun j => decide (j = i)) -
        BitString.monomial ℝ S (fun _ => false)) := by
  by_cases h : #S = 0
  · rw [card_eq_zero.mp h]
    simp
  by_cases h' : #S = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h'
    simp [monomial_singleton, bitVal]
  have hS : 1 < #S := by omega
  have h0 (i : ι) : ¬ ∀ j ∈ S, decide (j = i) = true := by
    intro he
    have hs : S ⊆ {i} := fun j hj => mem_singleton.mpr (of_decide_eq_true (he j hj))
    exact hS.not_ge (by simpa using card_le_card hs)
  have hn : ¬ ∀ _ ∈ S, false = true := by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #S)
    exact fun he => Bool.false_ne_true (he a ha)
  rw [derivative_X_pow, eval_mul, eval_pow, eval_X, zero_pow (by omega : #S - 1 ≠ 0), mul_zero]
  exact (sum_eq_zero fun i _ => by rw [monomial_apply, monomial_apply, ite_eq_right (h0 i),
    ite_eq_right hn, sub_zero]).symm

/-- The derivative of the diagonal multilinear extension at zero sums the
first differences. The extension retains the original degree bound. -/
private theorem averagePolynomial {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι d) :
    ∃ q : ℝ[X], q.natDegree ≤ d ∧ (∀ t : ℝ, q.eval t = bernoulliAverage t f) ∧
      (Polynomial.derivative q).eval 0 =
        ∑ i : ι, (f (fun j => decide (j = i)) - f (fun _ => false)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    refine ⟨X ^ #S, by rwa [natDegree_X_pow], ?_, derivativeMonomial S⟩
    intro t
    rw [eval_pow, eval_X, averageMonomial]
  | zero => exact ⟨0, by simp, fun t => by simp [bernoulliAverage], by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp, hpf, hd⟩ := hf
    obtain ⟨q, hq, hqg, he⟩ := hg
    refine ⟨p + q, natDegree_add_le_of_degree_le hp hq, ?_, ?_⟩
    · intro t
      rw [eval_add, hpf, hqg]
      exact (bernoulliAverage_add t f g).symm
    · rw [map_add, eval_add, hd, he, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
  | smul a f _ hf =>
    obtain ⟨p, hp, hpf, hd⟩ := hf
    refine ⟨C a * p, (natDegree_C_mul_le _ _).trans hp, ?_, ?_⟩
    · intro t
      rw [eval_mul, eval_C, hpf]
      exact (bernoulliAverage_const_mul t a f).symm
    · rw [derivative_C_mul, eval_mul, eval_C, hd, mul_sum]
      exact sum_congr rfl fun i _ => by simp [mul_sub]

/-- A polynomial with maximum modulus at zero and a zero at each neighbor
has at most twice the square of its degree many variables. -/
theorem neighbors {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι d)
    (hmax : ∀ x, |f x| ≤ |f (fun _ => false)|) (h0 : f (fun _ => false) ≠ 0)
    (h1 : ∀ i : ι, f (fun j => decide (j = i)) = 0) :
    Fintype.card ι ≤ 2 * d ^ 2 := by
  obtain ⟨q, hq, heval, hder⟩ := averagePolynomial hf
  let M := |f (fun _ => false)|
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : |q.eval t| ≤ M := by
    rw [heval, abs_le]
    constructor
    · have h := bernoulliAverage_mono ht.1 ht.2 (f := fun _ => -M) (g := f)
        fun x => (abs_le.mp (hmax x)).1
      rwa [bernoulliAverage_const] at h
    · have h := bernoulliAverage_mono ht.1 ht.2 (f := f) (g := fun _ => M)
        fun x => (abs_le.mp (hmax x)).2
      rwa [bernoulliAverage_const] at h
  have h := sub_mul_abs_eval_derivative_le hq zero_lt_one hb (Set.left_mem_Icc.mpr zero_le_one)
  rw [hder] at h
  have hh : (Fintype.card ι : ℝ) * M ≤ 2 * (d : ℝ)^2 * M := by
    simpa [h1, abs_mul, M] using h
  exact_mod_cast (le_of_mul_le_mul_right hh (abs_pos.mpr h0))

omit [Fintype ι] [DecidableEq ι] in
private theorem mux (j : ι) (a b : Bool) :
    (fun z : ι → Bool => bitVal ℝ (if z j then a else b)) ∈ lowDegree ℝ ι 1 := by
  cases a <;> cases b
  · simpa using const_mem_lowDegree (R := ℝ) (ι := ι) 1 0
  · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) j) using 1
    funext z
    cases h : z j <;> simp [h]
  · convert bitVal_mem_lowDegree (R := ℝ) j using 1
    funext z
    cases z j <;> simp
  · simpa using const_mem_lowDegree (R := ℝ) (ι := ι) 1 1

/-- Each maximal-degree support of V can change a maximizer of U to a
zero of U by varying only its own coordinates. Disjoint supports can do
so independently. -/
private theorem packing {U V : (ι → Bool) → ℝ} {k : ℕ}
    (hU : U ∈ lowDegree ℝ ι d) (hV : V ∈ lowDegree ℝ ι k)
    (hd : ∀ x, U x * V x = 0) (h0 : U (fun _ => false) ≠ 0)
    (F : Finset (Finset ι)) (hF : (F : Set (Finset ι)).PairwiseDisjoint id)
    (htop : ∀ S ∈ F, #S = k ∧ fourierCoeff V S ≠ 0) : #F ≤ 2 * d ^ 2 := by
  classical
  obtain ⟨x, -, hx⟩ := exists_max_image univ (fun z => |U z|) univ_nonempty
  have hx0 : U x ≠ 0 := abs_pos.mp ((abs_pos.mpr h0).trans_le (hx _ (mem_univ _)))
  have hh (S : F) : ∃ y, (∀ i, i ∉ S.val → y i = x i) ∧ U y = 0 := by
    obtain ⟨he, hn⟩ := htop S.val S.property
    have hmax (T : Finset ι) (h : S.val ⊂ T) : fourierCoeff V T = 0 :=
      fourierCoeff_eq_zero_of_mem_lowDegree hV (he ▸ card_lt_card h)
    obtain ⟨y, hy, hy'⟩ :=
      exists_ne_zero_on_face_of_fourierCoeff_maximal _ V hn hmax x
    exact ⟨y, hy, (mul_eq_zero.mp (hd y)).resolve_right hy'⟩
  choose y hy hz using hh
  let φ : (F → Bool) → ι → Bool := fun z i =>
    if h : ∃ S : F, i ∈ S.val then
      if z h.choose then y h.choose i else x i
    else x i
  have hφ (i : ι) : (fun z => bitVal ℝ (φ z i)) ∈ lowDegree ℝ F 1 := by
    by_cases hi : ∃ S : F, i ∈ S.val
    · simpa only [φ, dite_eq_left hi] using mux hi.choose (y hi.choose i) (x i)
    · simpa only [φ, dite_eq_right hi] using const_mem_lowDegree (ι := F) 1 (bitVal ℝ (x i))
  have hφ0 : φ (fun _ => false) = x := by
    funext i
    unfold φ
    split <;> simp
  have hφ1 (S : F) : φ (fun T => decide (T = S)) = y S := by
    funext i
    unfold φ
    split_ifs with h h'
    · rw [of_decide_eq_true h']
    · symm
      apply hy
      intro hi
      have hne : h.choose ≠ S := fun he => h' (decide_eq_true he)
      have hd' : Disjoint h.choose.val S.val :=
        hF h.choose.property S.property (fun he => hne (Subtype.ext he))
      exact Finset.disjoint_left.mp hd' h.choose_spec hi
    · exact (hy S i (fun hi => h ⟨S, hi⟩)).symm
  rw [← Fintype.card_coe F]
  apply neighbors (comp_mem_lowDegree (φ := φ) hφ hU)
  · intro z
    rw [hφ0]
    exact hx _ (mem_univ _)
  · rwa [hφ0]
  · intro S
    rw [hφ1, hz]

/-- Restricting to zero on a set that hits every top Fourier support
lowers the degree. -/
private theorem dropDegree {V : (ι → Bool) → ℝ} {k : ℕ} (hV : V ∈ lowDegree ℝ ι (k + 1))
    (P : Finset ι) (hhit : ∀ S, #S = k + 1 → fourierCoeff V S ≠ 0 → ¬Disjoint S P) :
    (fun x => V (P.piecewise (fun _ => false) x)) ∈ lowDegree ℝ ι k := by
  apply mem_lowDegree_iff_fourierCoeff_eq_zero.mpr
  intro S hS
  simp_rw [← piecewise_compl P, fourierCoeff_piecewise]
  apply sum_eq_zero
  intro T hT
  by_cases hn : fourierCoeff V T = 0
  · rw [hn, zero_mul]
  have hle : #T ≤ k + 1 :=
    le_of_not_gt fun h => hn (fourierCoeff_eq_zero_of_mem_lowDegree hV h)
  have hsub : S ⊆ T := (mem_filter.mp hT).2 ▸ inter_subset_left
  have hst := card_le_card hsub
  have he : S = T := eq_of_subset_of_card_le hsub (by omega)
  have hsub' : S ⊆ Pᶜ := (mem_filter.mp hT).2 ▸ inter_subset_right
  exact (hhit T (by omega) hn (Finset.subset_compl_iff_disjoint_right.mp
    (he ▸ hsub'))).elim

/-- A maximal disjoint family of top supports gives the desired hitting set. -/
private theorem hitTop {U V : (ι → Bool) → ℝ} {k : ℕ}
    (hU : U ∈ lowDegree ℝ ι d) (hV : V ∈ lowDegree ℝ ι (k + 1))
    (hd : ∀ x, U x * V x = 0) (h0 : U (fun _ => false) ≠ 0) :
    ∃ P : Finset ι, #P ≤ 2 * d ^ 2 * (k + 1) ∧
      (fun x => V (P.piecewise (fun _ => false) x)) ∈ lowDegree ℝ ι k := by
  classical
  let top : Finset ι → Prop := fun S => #S = k + 1 ∧ fourierCoeff V S ≠ 0
  let packs : Finset (Finset (Finset ι)) := {F : Finset (Finset ι) |
    (F : Set (Finset ι)).PairwiseDisjoint id ∧ ∀ S ∈ F, top S}
  have hne : (packs : Finset (Finset (Finset ι))).Nonempty := ⟨∅, by simp [packs]⟩
  obtain ⟨F, hF, hmax⟩ := exists_max_image packs card hne
  obtain ⟨hp, ht⟩ := (mem_filter.mp hF).2
  have hb := packing hU hV hd h0 F hp ht
  refine ⟨F.biUnion id, ?_, dropDegree hV _ ?_⟩
  · calc
      _ ≤ ∑ S ∈ F, #(id S) := card_biUnion_le
      _ = ∑ _ ∈ F, (k + 1) := sum_congr rfl fun S hS => (ht S hS).1
      _ = #F * (k + 1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  · intro S he hn hs
    have hdis := (Finset.disjoint_biUnion_right S F id).mp hs
    have hsn : S ∉ F := by
      intro hsf
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #S)
      exact Finset.disjoint_left.mp (hdis S hsf) ha ha
    have hnew : insert S F ∈ packs := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · rw [coe_insert]
        exact hp.insert fun T hT _ => hdis T hT
      · intro T hT
        rcases mem_insert.mp hT with rfl | h
        · exact ⟨he, hn⟩
        · exact ht T h
    have hbad := hmax _ hnew
    rw [card_insert_of_notMem hsn] at hbad
    omega

/-- Repeat the restriction until V is constant. It must then vanish, since
the restrictions leave zero fixed. Thus every nonzero singleton of V
lies in the union of the chosen sets. -/
private theorem cover {U V : (ι → Bool) → ℝ} {k : ℕ}
    (hU : U ∈ lowDegree ℝ ι d) (hV : V ∈ lowDegree ℝ ι k)
    (hd : ∀ x, U x * V x = 0) (h0 : U (fun _ => false) ≠ 0) :
    ∃ A : Finset ι, #A ≤ d ^ 2 * k * (k + 1) ∧
      ∀ i, V (fun j => decide (j = i)) ≠ 0 → i ∈ A := by
  induction k generalizing U V with
  | zero =>
    have hmax (T : Finset ι) (ht : ∅ ⊂ T) : fourierCoeff V T = 0 :=
      fourierCoeff_eq_zero_of_mem_lowDegree hV (card_pos.mpr (empty_ssubset.mp ht))
    have hv : V (fun _ => false) = 0 := (mul_eq_zero.mp (hd _)).resolve_left h0
    refine ⟨∅, by simp, fun i hi => (hi ?_).elim⟩
    rw [apply_eq_fourierCoeff_empty_of_maximal hmax,
      ← apply_eq_fourierCoeff_empty_of_maximal hmax (fun _ => false), hv]
  | succ k ih =>
    obtain ⟨P, hP, hV'⟩ := hitTop hU hV hd h0
    have hU' := piecewise_mem_lowDegree hU P (fun _ => false)
    obtain ⟨A, hA, hcov⟩ := ih hU' hV' (fun x => hd _) (by rwa [piecewise_same])
    refine ⟨P ∪ A, ?_, ?_⟩
    · calc
        _ ≤ #P + #A := card_union_le P A
        _ ≤ 2 * d ^ 2 * (k + 1) + d ^ 2 * k * (k + 1) := Nat.add_le_add hP hA
        _ = d ^ 2 * (k + 1) * (k + 1 + 1) := by ring
    · intro i hi
      by_cases hip : i ∈ P
      · exact mem_union_left _ hip
      have he : P.piecewise (fun _ => false) (fun j => decide (j = i)) =
          fun j => decide (j = i) := by
        funext j
        by_cases hj : j ∈ P
        · have hne : j ≠ i := fun h => hip (h ▸ hj)
          simp [hj, hne]
        · simp [hj]
      exact mem_union_right _ (hcov i (by rwa [he]))

/-- Degree-sensitive separation bound for disjointly supported real
polynomials which distinguish zero from all singleton inputs. -/
theorem separateDegrees {U V : (ι → Bool) → ℝ} {k : ℕ}
    (hU : U ∈ lowDegree ℝ ι d) (hV : V ∈ lowDegree ℝ ι k)
    (hd : ∀ x, U x * V x = 0) (h0 : U (fun _ => false) ≠ 0)
    (h1 : ∀ i, V (fun j => decide (j = i)) ≠ 0) :
    Fintype.card ι ≤ d ^ 2 * k * (k + 1) := by
  obtain ⟨A, hA, hcov⟩ := cover hU hV hd h0
  have he : A = univ := eq_univ_of_forall fun i => hcov i (h1 i)
  rwa [he, card_univ] at hA

/-- Two degree-d polynomials with disjoint supports cannot separate
the origin from all its neighbors in dimension greater than 2 d⁴. -/
theorem separate {m d : ℕ} {U V : BitString m → ℝ}
    (hU : U ∈ lowDegree ℝ (Fin m) d) (hV : V ∈ lowDegree ℝ (Fin m) d)
    (hd : ∀ x, U x * V x = 0) (h0 : U (fun _ => false) ≠ 0)
    (h1 : ∀ i : Fin m, V (fun j => decide (j = i)) ≠ 0) :
    m ≤ 2 * d ^ 4 := by
  have h := separateDegrees hU hV hd h0 h1
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  by_cases he : d = 0
  · simp [he]
  calc
    _ ≤ d ^ 2 * d * (2 * d) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * d ^ 4 := by ring

end RR
