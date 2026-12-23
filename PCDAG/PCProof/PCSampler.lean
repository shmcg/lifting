import PCProof.PCDistribution
import PCProof.PCThinning

/-! # Sampling the one-sided masks and padded addresses -/
namespace PCAll.Sampling
open Finset Thinning
open scoped Classical
noncomputable section

variable {I Q : Type} [DecidableEq I] [Fintype I] [DecidableEq Q] [Fintype Q] [Nonempty Q]

/-- A true bit reads address q. A false bit pads with an independent dummy. -/
def likelihood (J : Finset Q) (t : Bool × Q) : ℝ :=
  if t.1 then Thinning.read activation J (some t.2)
  else Thinning.read activation J none / Fintype.card Q

omit [Nonempty Q] in
theorem lnonneg (J : Finset Q) (t : Bool × Q) : 0 ≤ likelihood J t := by
  unfold likelihood
  split
  · exact read_nonneg activation_pos.le activation_le _ _
  · exact div_nonneg (read_nonneg activation_pos.le activation_le _ _) (by positivity)

theorem lsum (J : Finset Q) : ∑ t, likelihood J t = 1 := by
  have hn : (Fintype.card Q : ℝ) ≠ 0 := by positivity
  have h : (∑ x : Q, Thinning.read activation J (some x)) =
      ∑ x ∈ J, Thinning.read activation J (some x) :=
    (sum_subset (subset_univ J) (fun i _ hi => by simp [Thinning.read,hi])).symm
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [likelihood, ↓reduceIte, Bool.false_eq_true,h,sum_const,card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ hn]
  exact (add_comm _ _).trans (read_total _ _)

def fromMask (P : Finset Q) (t : Bool × Q) :=
  ∑ J ∈ P.powerset, weight (1/3) P J * likelihood J t

def marginal (t : Bool × Q) :=
  ∑ P : Finset Q, weight Erase.rate univ P * fromMask P t

omit [Nonempty Q] in
theorem eq_marginal (q q' : Q) : marginal (true,q) = marginal (true,q') := by
  let e := Equiv.swap q q'
  have hm (J : Finset Q) : q ∈ J ↔ q' ∈ e.finsetCongr J := by
    change q ∈ J ↔ q' ∈ J.map e.toEmbedding
    rw [mem_map]
    constructor
    · exact fun h => ⟨q,h,Equiv.swap_apply_left _ _⟩
    · rintro ⟨x,hx,h⟩
      have ex : x = q := e.injective (h.trans (Equiv.swap_apply_left _ _).symm)
      exact ex ▸ hx
  unfold marginal
  apply Fintype.sum_equiv e.finsetCongr
  intro P
  have hc (J : Finset Q) : (e.finsetCongr J).card = J.card := card_map _
  rw [show weight Erase.rate univ (e.finsetCongr P) = weight Erase.rate univ P by
    simp only [weight,hc]]
  congr 1
  unfold fromMask
  apply sum_bij (fun J _ => e.finsetCongr J)
  · exact fun J h => mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp h))
  · exact fun _ _ _ _ => fun he => e.finsetCongr.injective he
  · intro J h
    obtain ⟨A,rfl⟩ := e.finsetCongr.surjective J
    exact ⟨A,mem_powerset.mpr (map_subset_map.mp (mem_powerset.mp h)),rfl⟩
  · intro J _
    simp only [weight,likelihood,Thinning.read,↓reduceIte,hc,←hm]

theorem marginal_total : ∑ t : Bool × Q, marginal t = 1 := by
  unfold marginal fromMask
  rw [sum_comm]
  simp_rw [← mul_sum]
  have h (P : Finset Q) :
      ∑ t, ∑ J ∈ P.powerset, weight (1/3) P J * likelihood J t = 1 := by
    rw [sum_comm]
    simp_rw [← mul_sum, lsum, mul_one]
    unfold weight
    rw [sum_pow_mul_eq_add_pow, add_sub_cancel,one_pow]
  simp_rw [h,mul_one]
  exact Erase.weight_total _

/-- By exchangeability all read addresses have the same mass. The empty-read
outcome supplies exactly the other half of the padded distribution. -/
theorem uniform (hQ : Fintype.card Q = 32768) (t : Bool × Q) :
    marginal t = 1 / (2 * Fintype.card Q) := by
  have hfalse (q : Q) : marginal (false,q) = (1/2 : ℝ) / Fintype.card Q := by
    rw [← fair_owner (univ : Finset Q) (by rwa [card_univ]), powerset_univ]
    unfold marginal fromMask
    simp only [mass, joint, likelihood, Bool.false_eq_true, ↓reduceIte,
      empty_subset, filter_true, ← mul_div_assoc, ← sum_div, Erase.rate]
  obtain ⟨b,q⟩ := t
  cases b
  · rw [hfalse]; ring
  · have h := marginal_total (Q := Q)
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
    have hn : (Fintype.card Q : ℝ) ≠ 0 := by positivity
    simp only [fun q' => eq_marginal q' q,hfalse,sum_const,card_univ,nsmul_eq_mul,
      mul_div_cancel₀ _ hn] at h
    field_simp
    linarith

def row (P : Finset (I × Q)) (i : I) : Finset Q := univ.filter fun q => (i,q) ∈ P

omit [Fintype I] [Nonempty Q] in
@[simp] theorem mr (P : Finset (I × Q)) (i : I) (q : Q) :
    q ∈ row P i ↔ (i,q) ∈ P := by simp [row]

omit [Nonempty Q] in
theorem row_card (P : Finset (I × Q)) : ∑ i, (row P i).card = P.card := by
  have h (i : I) : (row P i).card = (P.filter fun x => x.1 = i).card := by
    apply card_bij (fun q _ => (i,q))
    · exact fun q hq => mem_filter.mpr ⟨(mr _ _ _).mp hq,rfl⟩
    · exact fun _ _ _ _ he => congrArg Prod.snd he
    · rintro ⟨j,q⟩ hj
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      change j = i at h2
      subst j
      exact ⟨q,(mr _ _ _).mpr h1,rfl⟩
  simp_rw [h]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

omit [Nonempty Q] in
theorem row_weight (p : ℝ) (P S : Finset (I × Q)) (h : S ⊆ P) :
    ∏ i, weight p (row P i) (row S i) = weight p P S := by
  have hm (i) : (row S i).card ≤ (row P i).card :=
    card_le_card fun q hq => (mr _ _ _).mpr (h ((mr _ _ _).mp hq))
  simp only [weight,prod_mul_distrib,prod_pow_eq_pow_sum]
  have e : ∑ i, ((row P i).card - (row S i).card) = P.card - S.card := by
    have h1 : (∑ i, ((row P i).card - (row S i).card)) + ∑ i, (row S i).card = P.card := by
      rw [←sum_add_distrib]
      simp_rw [fun i => Nat.sub_add_cancel (hm i), row_card]
    rw [row_card] at h1
    omega
  rw [e,row_card]

omit [Nonempty Q] in
/-- Split a sum over submasks into independent sums over the rows. -/
theorem row_sum (P : Finset (I × Q)) (f : I → Finset Q → ℝ) :
    (∑ S ∈ P.powerset, ∏ i, f i (row S i)) =
      ∏ i, ∑ J ∈ (row P i).powerset, f i J := by
  rw [prod_univ_sum]
  apply sum_bij (fun S _ => row S)
  · intro S hS
    exact Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr fun q hq =>
      (mr _ _ _).mpr (mem_powerset.mp hS ((mr _ _ _).mp hq))
  · intro S _ T _ e
    ext ⟨i,q⟩
    rw [← mr,← mr,e]
  · intro t ht
    let S := univ.filter fun z : I × Q => z.2 ∈ t z.1
    refine ⟨S,mem_powerset.mpr ?_,?_⟩
    · rintro ⟨i,q⟩ hq
      exact (mr _ _ _).mp ((mem_powerset.mp (Fintype.mem_piFinset.mp ht i))
        (mem_filter.mp hq).2)
    · funext i
      ext q
      simp [S]
  · exact fun _ _ => rfl

abbrev T (I Q : Type) := I → Bool × Q

def full (P : Finset (I × Q)) (S : Finset P) : Finset (I × Q) :=
  S.map (Function.Embedding.subtype _)

omit [DecidableEq I] [Fintype I] [DecidableEq Q] [Fintype Q] [Nonempty Q] in
theorem inside (P : Finset (I × Q)) (S : Finset P) : full P S ⊆ P := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_map.mp hx
  exact y.property

omit [Fintype I] [Fintype Q] [Nonempty Q] in
theorem full_sum (P : Finset (I × Q)) (f : Finset (I × Q) → ℝ) :
    (∑ S : Finset P, f (full P S)) = ∑ S ∈ P.powerset, f S := by
  apply sum_bij (fun S _ => full P S)
  · exact fun S _ => mem_powerset.mpr (inside _ _)
  · exact fun _ _ _ _ he => map_injective _ he
  · intro S h
    refine ⟨univ.filter fun i : P => i.val ∈ S, mem_univ _, ?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      exact (mem_filter.mp hx).2
    · intro hi
      exact mem_map.mpr ⟨⟨i,mem_powerset.mp h hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  · exact fun _ _ => rfl

/-- Conditional mass of the second mask S and padded word t given the first mask P. -/
def kernel (P : Finset (I × Q)) (S : Finset P) (t : T I Q) :=
  weight (1/3) P (full P S) * ∏ i, likelihood (row (full P S) i) (t i)

omit [Nonempty Q] in
theorem kernel_total (P : Finset (I × Q)) (t : T I Q) :
    ∑ S, kernel P S t = ∏ i, fromMask (row P i) (t i) := by
  unfold kernel
  rw [full_sum P (fun S => weight (1/3) P S * ∏ i, likelihood (row S i) (t i))]
  refine Eq.trans ?_ (row_sum P (fun i J => weight (1/3) (row P i) J * likelihood J (t i)))
  apply sum_congr rfl
  intro S hS
  rw [prod_mul_distrib,row_weight _ _ _ (mem_powerset.mp hS)]


def massA (P : Finset (I × Q)) (t : T I Q) :=
  weight Erase.rate univ P * ∑ S, kernel P S t

omit [Nonempty Q] in
theorem kn (P : Finset (I × Q)) (S : Finset P) (t : T I Q) : 0 ≤ kernel P S t :=
  mul_nonneg (weight_nonneg (by norm_num) (by norm_num) _ _)
    (prod_nonneg fun i _ => lnonneg _ _)

theorem totalA (hQ : Fintype.card Q = 32768) (t : T I Q) :
    ∑ P, massA P t = 1 / ((Fintype.card (I → Bool) : ℝ) * Fintype.card (I → Q)) := by
  have eq := row_sum (univ : Finset (I × Q))
    (fun i J => weight Erase.rate univ J * fromMask J (t i))
  have hu (i : I) : row (univ : Finset (I × Q)) i = univ := by ext; simp
  simp only [hu, powerset_univ, prod_mul_distrib] at eq
  have hh (P : Finset (I × Q)) : (∏ i, weight Erase.rate univ (row P i)) =
      weight Erase.rate univ P := by
    simpa only [hu] using row_weight Erase.rate univ P (subset_univ _)
  simp_rw [hh] at eq
  simp_rw [massA, kernel_total]
  rw [eq]
  change (∏ i, marginal (t i)) = _
  simp only [uniform hQ, prod_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,mul_pow]

def readT (P : Finset (I × Q)) (t : T I Q) :=
  readSet P (fun i => (t i).1 = true) (fun i => (t i).2)

/-- Forget the dummy addresses and keep only the set of cells read. -/
def Jlaw (P : Finset (I × Q)) (X S : Finset P) :=
  ∑ t with readT P t = X, kernel P S t

theorem law (P : Finset (I × Q)) (S : Finset P) :
    ∑ X, Jlaw P X S = layerWeight (Fintype.card P) S.card := by
  unfold Jlaw kernel
  rw [sum_fiberwise,←mul_sum,←Fintype.prod_sum
    (fun i t => likelihood (row (full P S) i) t)]
  simp only [lsum,prod_const_one,mul_one]
  have hs : S.card ≤ P.card := by simpa using card_le_univ S
  have h : P.card = (P.card-S.card)+S.card := by omega
  simp only [weight, full, card_map,layerWeight,Fintype.card_coe]
  conv_rhs => lhs; rw [h,pow_add]
  rw [mul_assoc, ←mul_pow,show (2/3:ℝ)*(1/2)=1/3 by norm_num,show (1-1/3 : ℝ)=2/3 by norm_num]
  ring

omit [Nonempty Q] in
theorem support (P : Finset (I × Q)) (S : Finset P) (t : T I Q) (h : kernel P S t ≠ 0)
    (i : I) (ht : (t i).1 = true) : (i,(t i).2) ∈ full P S := by
  by_contra he
  have hz : likelihood (row (full P S) i) (t i) = 0 := by
    simp [likelihood,ht,Thinning.read,he]
  exact h (by unfold kernel; rw [prod_eq_zero (mem_univ i) hz, mul_zero])

abbrev Atom (I Q : Type) [Fintype I] [Fintype Q] [DecidableEq I] [DecidableEq Q] :=
  {z : Finset (I × Q) × T I Q // massA z.1 z.2 ≠ 0}

omit [Nonempty Q] in
theorem push (f : Finset (I × Q) → T I Q → ℝ) :
    (∑ z : Atom I Q, massA z.val.1 z.val.2 * f z.val.1 z.val.2) =
      ∑ P, ∑ t, massA P t * f P t := by
  let F (z : Finset (I × Q) × T I Q) := massA z.1 z.2 * f z.1 z.2
  let A := univ.filter fun z : Finset (I × Q) × T I Q => massA z.1 z.2 ≠ 0
  have hh : (∑ z ∈ A, F z) = ∑ z : Atom I Q, F z.val := sum_subtype _ (by simp [A]) _
  rw [sum_subset (subset_univ A) (fun z _ hz => by
    have he : massA z.1 z.2 = 0 := by simpa [A] using hz
    simp [F,he]),Fintype.sum_prod_type] at hh
  exact hh.symm

def side (hQ : Fintype.card Q = 32768) : Coupling.Side (Atom I Q) I Q where
  p z := massA z.val.1 z.val.2
  active z i := (z.val.2 i).1
  addr z i := (z.val.2 i).2
  nonneg z := mul_nonneg (Erase.weight_pos _).le (sum_nonneg fun _ _ => kn _ _ _)
  total := by
    have h := push (I:=I) (Q:=Q) (fun _ _ => 1)
    simp only [mul_one] at h
    rw [h,sum_comm]
    simp only [totalA hQ,sum_const,card_univ,nsmul_eq_mul]
    have he : Fintype.card (T I Q) = Fintype.card (I → Bool) * Fintype.card (I → Q) := by
      simp [T,Fintype.card_prod,mul_pow]
    rw [he,Nat.cast_mul,mul_div_cancel₀ _ (by positivity)]
  uniform o a := by
    let t : T I Q := fun i => (o i,a i)
    have h := push (fun _ v => if v = t then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte,totalA hQ] at h
    rw [sum_filter,←h]
    apply sum_congr rfl
    intro z _
    have he : ((fun i => (z.val.2 i).1) = o ∧ (fun i => (z.val.2 i).2) = a) ↔
        z.val.2 = t :=
      ⟨fun h => funext fun i => Prod.ext (congrFun h.1 i) (congrFun h.2 i),
       fun hh => by rw [hh]; exact ⟨rfl,rfl⟩⟩
    simp only [he]

omit [Nonempty Q] in
theorem Jn (P : Finset (I × Q)) (X S : Finset P) : 0 ≤ Jlaw P X S :=
  sum_nonneg fun _ _ => kn _ _ _

omit [Nonempty Q] in
theorem Js (P : Finset (I × Q)) (X S : Finset P) (h : Jlaw P X S ≠ 0) : X ⊆ S := by
  obtain ⟨t,ht,hn⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← (mem_filter.mp ht).2]
  intro i hi
  simp only [readT,readSet,mem_filter,mem_univ,true_and] at hi
  obtain ⟨ha,hq⟩ := hi
  have he : i.val ∈ full P S := by
    have hg := support P S t hn i.val.1 ha
    rw [←hq] at hg
    exact hg
  obtain ⟨j,hj,hij⟩ := mem_map.mp he
  exact (show j = i from Subtype.ext hij) ▸ hj

/-- Only the likelihood on one row changes upon adding a cell to S. -/
theorem Ji (P : Finset (I × Q)) (X S : Finset P) (x : P) (h : x ∉ S) :
    Jlaw P X S ≤ 5 * Jlaw P X (insert x S) := by
  have hi : x.val ∉ full P S := by
    intro hx
    obtain ⟨j,hj,hij⟩ := mem_map.mp hx
    exact h ((show j = x from Subtype.ext hij) ▸ hj)
  have he : full P (insert x S) = insert x.val (full P S) := map_insert _ _ _
  have hc := card_le_card (inside P (insert x S))
  rw [he,card_insert_of_notMem hi] at hc
  have hw : weight (1/3) P (full P S) = 2 * weight (1/3) P (full P (insert x S)) := by
    unfold weight
    rw [he,card_insert_of_notMem hi,
      show P.card - (full P S).card = P.card - ((full P S).card + 1) + 1 by omega,
      pow_succ,pow_succ]
    ring
  let i := x.val.1
  let q := x.val.2
  have hr : row (full P (insert x S)) i = insert q (row (full P S) i) := by
    ext z
    rw [he, mr, mem_insert, mem_insert,mr]
    simp [i,q,Prod.ext_iff]
  have hq : q ∉ row (full P S) i := fun hz => hi ((mr _ _ _).mp hz)
  unfold Jlaw
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  let f (A : Finset P) (j : I) := likelihood (row (full P A) j) (t j)
  have hex : (∏ j ∈ univ.erase i, f (insert x S) j) = ∏ j ∈ univ.erase i, f S j := by
    apply prod_congr rfl
    intro j hj
    have hji : j ≠ x.val.1 := (mem_erase.mp hj).1
    have hjr : row (full P (insert x S)) j = row (full P S) j := by
      ext z
      simp [he,Prod.ext_iff,hji]
    simp only [f,hjr]
  have hl : 2 * f S i ≤ 5 * f (insert x S) i := by
    unfold f likelihood
    rw [hr]
    split
    · exact read_insert activation_pos.le activation_le hq _
    · rw [← mul_div_assoc,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (read_insert activation_pos.le activation_le hq _) (by positivity)
  change weight _ _ _ * (∏ j, f S j) ≤ 5 * (weight _ _ _ * (∏ j, f (insert x S) j))
  rw [hw,← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul _ (f (insert x S)) (mem_univ i),hex]
  have h0 : 0 ≤ weight (1/3) P (full P (insert x S)) * ∏ j ∈ univ.erase i, f S j :=
    mul_nonneg (weight_nonneg (by norm_num) (by norm_num) _ _) (prod_nonneg fun _ _ => lnonneg _ _)
  linarith only [mul_le_mul_of_nonneg_left hl h0]

def score (P : Finset (I × Q)) (X U : Finset P) :=
  ∑ S with X ∪ U ⊆ S, Jlaw P X S

theorem score_insert (P : Finset (I × Q)) (X U : Finset P) (i : P) :
    score P X U ≤ 6 * score P X (insert i U) := by
  let A := univ.filter fun J : Finset P => X ∪ U ⊆ J
  let B := A.filter fun J => i ∉ J
  let C := A.filter fun J => i ∈ J
  have hC : C = univ.filter fun J => X ∪ insert i U ⊆ J := by
    ext J
    simp [C,A,union_subset_iff,insert_subset_iff,and_assoc,and_comm]
  have hsub : B.image (insert i) ⊆ C := by
    intro K hK
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hK
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp (mem_filter.mp hJ).1).2.trans (subset_insert _ _)⟩,mem_insert_self _ _⟩
  have hinj : Set.InjOn (insert i) (↑B : Set (Finset P)) :=
    fun _ hs _ ht => insert_erase_invOn.2.injOn (mem_filter.mp hs).2 (mem_filter.mp ht).2
  have hB : (∑ J ∈ B, Jlaw P X J) ≤ 5 * ∑ J ∈ C, Jlaw P X J := by
    calc
      _ ≤ ∑ J ∈ B, 5 * Jlaw P X (insert i J) :=
        sum_le_sum fun J hJ => Ji P X J i (mem_filter.mp hJ).2
      _ = 5 * ∑ J ∈ B.image (insert i), Jlaw P X J := by rw [sum_image hinj,mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
        (fun J _ _ => Jn P X J)) (by norm_num)
  have hsum : (∑ J ∈ C, Jlaw P X J) + (∑ J ∈ B, Jlaw P X J) = score P X U :=
    sum_filter_add_sum_filter_not A (fun J => i ∈ J) (Jlaw P X)
  have he : score P X (insert i U) = ∑ J ∈ C, Jlaw P X J := by rw [hC]; rfl
  rw [he]
  linarith only [hsum,hB]

/-- Force all the required extra cells one at a time. -/
theorem charge (P : Finset (I × Q)) (X U : Finset P) (r : ℕ) (hr : U.card ≤ r) :
    (∑ S, Jlaw P X S) ≤ (8:ℝ)^r * score P X U := by
  have h : (∑ S, Jlaw P X S) ≤ (6:ℝ)^U.card * score P X U := by
    clear hr
    induction U using Finset.induction_on with
    | empty =>
      simp only [score,union_empty,card_empty,pow_zero,one_mul]
      apply le_of_eq
      symm
      exact sum_subset (filter_subset _ _) (fun S hs hn => by
        by_contra ne
        exact hn (mem_filter.mpr ⟨hs,Js P X S ne⟩))
    | @insert i T hi ih =>
      rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (score_insert P X T i) (by positivity))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => Jn _ _ _))
  exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (6:ℝ) ≤ 8) _).trans
    (pow_le_pow_right₀ (by norm_num) hr)

/-- Concrete one-sided sampling law for the crossed gadget. The nonzero
support subtype ensures the selected addresses lie in the first mask. -/
def sampler (hQ : Fintype.card Q = 32768) : Sampler I Q (Atom I Q) where
  side := side hQ
  mask z := z.val.1
  used z i hi := by
    have hn : (∑ S, kernel z.val.1 S z.val.2) ≠ 0 := right_ne_zero_of_mul z.property
    obtain ⟨S,_,hs⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact inside _ _ (support _ _ _ hs i hi)
  joint := Jlaw
  nn := Jn
  law := law
  charge := charge
  marginal P X := by
    have h := push (fun A t => if A = P ∧ readT P t = X then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    rw [sum_filter]
    refine h.trans ?_
    rw [sum_eq_single P]
    · simp only [true_and,Jlaw, massA]
      rw [sum_comm,mul_sum]
      rw [sum_filter]
    · intro A _ hA
      simp [hA]
    · simp

end
end PCAll.Sampling
