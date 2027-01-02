module

public import Lifting.PHCC.Amplification

/-! Exact degree recovery for gadgets with three distinct rows. -/

@[expose] public section

namespace PHCC

/-- The forward difference of a field-valued weight profile. -/
def Δ {K : Type} [AddCommGroup K] (F : ℕ → K) (t : ℕ) : K :=
  F (t+1) - F t

/-- Three distinct rows, with no requirement on the names of the inputs. -/
def ThreeRows {X Y : Type} (g : X → Y → Bool) : Prop :=
  ∃ a b c : X, g a ≠ g b ∧ g a ≠ g c ∧ g b ≠ g c

end PHCC

/-!
# A full-column-rank restriction from three distinct gadget rows

First select two columns on which all three rows remain distinct. Each
of the two columns can be isolated by subtracting rows which agree on
the other column. Applying these differences to a linear relation on
the lifted columns reduces the number of coordinates by one and replaces
the weight profile by its forward difference.
-/

namespace PHCC
variable {X Y : Type} {g : X → Y → Bool}

theorem ThreeRows.depends (hg : ThreeRows g) : DependsOnBoth g := by
  obtain ⟨a,b,c,hab,hac,hbc⟩ := hg
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hab
  refine ⟨⟨a,b,y,hy⟩, ?_⟩
  by_contra hf
  push Not at hf
  have h₁ : g a y ≠ g c y := by
    intro he
    exact hac (funext fun z => (hf a z y).trans (he.trans (hf c y z)))
  have h₂ : g b y ≠ g c y := by
    intro he
    exact hbc (funext fun z => (hf b z y).trans (he.trans (hf c y z)))
  cases h : g c y <;> cases h' : g a y <;> cases h'' : g b y <;> simp_all

namespace ThreeRank

private def Isolates (h : Fin 3 → Bool → Bool) : Prop :=
  ∀ k, ∃ a b, h a k = true ∧ h b k = false ∧ h a (!k) = h b (!k)

private def table (a b c d e f : Bool) (i : Fin 3) (k : Bool) : Bool :=
  if i = 0 then (if k then a else b)
  else if i = 1 then (if k then c else d)
  else (if k then e else f)

private theorem corners : ∀ a b c d e f : Bool,
    (a,b) ≠ (c,d) → (a,b) ≠ (e,f) → (c,d) ≠ (e,f) →
      ∀ k, ∃ i j, table a b c d e f i k = true ∧ table a b c d e f j k = false ∧
        table a b c d e f i (!k) = table a b c d e f j (!k) := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem corners_of_three (hg : ThreeRows g) :
    ∃ (A : Fin 3 → X) (B : Bool → Y), Isolates (fun i k => g (A i) (B k)) := by
  obtain ⟨a,b,c,hab,hac,hbc⟩ := hg
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hab
  have hz : ∃ z, (g a y, g a z) ≠ (g c y, g c z) ∧ (g b y, g b z) ≠ (g c y, g c z) := by
    by_cases he : g a y = g c y
    · obtain ⟨z,hz⟩ := Function.ne_iff.mp hac
      refine ⟨z, fun h => hz (congrArg Prod.snd h), ?_⟩
      exact fun h => hy (he.trans (congrArg Prod.fst h).symm)
    · obtain ⟨z,hz⟩ := Function.ne_iff.mp hbc
      exact ⟨z, fun h => he (congrArg Prod.fst h), fun h => hz (congrArg Prod.snd h)⟩
  obtain ⟨z,hac',hbc'⟩ := hz
  let A := fun i : Fin 3 => if i = 0 then a else if i = 1 then b else c
  let B := fun k : Bool => if k then y else z
  have he : (fun i k => g (A i) (B k)) =
      table (g a y) (g a z) (g b y) (g b z) (g c y) (g c z) := by
    funext i k
    unfold A B table
    split <;> split <;> try rfl
    all_goals split <;> rfl
  refine ⟨A, B, ?_⟩
  rw [he]
  exact corners _ _ _ _ _ _ (fun h => hy (congrArg Prod.fst h)) hac' hbc'

variable {K : Type} [Field K] {j : ℕ} {h : Fin 3 → Bool → Bool}
private abbrev cons {α : Type} (a : α) (w : Fin j → α) :=
  Fin.cons (α := fun _ => α) a w

private def block (h : Fin 3 → Bool → Bool) (F : ℕ → K) (t : ℕ)
    (c : Bits (j+1) → K) (x : Fin j → Fin 3) (k b : Bool) : K :=
  ∑ y : Bits j, c (cons k y) * F (t + gadgetWeight h x y + b.toNat)

private theorem split_relation (F : ℕ → K) (t : ℕ) (c : Bits (j+1) → K)
    (hc : ∀ x, (∑ y, c y * F (t + gadgetWeight h x y)) = 0)
    (x : Fin j → Fin 3) (a : Fin 3) :
    block h F t c x true (h a true) + block h F t c x false (h a false) = 0 := by
  have hs := hc (cons a x)
  rw [← (Fin.consEquiv (n := j) (fun _ => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool] at hs
  have he (b : Bool) (y : Bits j) :
      t + gadgetWeight h (cons a x) (cons b y) =
      t + gadgetWeight h x y + (h a b).toNat := by
    unfold gadgetWeight
    rw [Fin.sum_univ_succ]
    simp only [cons, Fin.cons_zero, Fin.cons_succ]
    omega
  change (∑ y : Bits j, c (cons true y) *
    F (t + gadgetWeight h (cons a x) (cons true y))) +
    (∑ y : Bits j, c (cons false y) *
    F (t + gadgetWeight h (cons a x) (cons false y))) = 0 at hs
  simp_rw [he] at hs
  exact hs

private theorem difference_relation (hi : Isolates h)
    (F : ℕ → K) (t : ℕ) (c : Bits (j+1) → K)
    (hc : ∀ x, (∑ y, c y * F (t + gadgetWeight h x y)) = 0)
    (k : Bool) (x : Fin j → Fin 3) :
    (∑ y : Bits j, c (cons k y) * Δ F (t + gadgetWeight h x y)) = 0 := by
  obtain ⟨a,b,ha,hb,he⟩ := hi k
  have hsum := (split_relation F t c hc x a).trans (split_relation F t c hc x b).symm
  have hsame : block h F t c x k true = block h F t c x k false := by
    cases k
    · change h a true = h b true at he
      rw [ha,hb,he] at hsum
      exact add_left_cancel hsum
    · change h a false = h b false at he
      rw [ha,hb,he] at hsum
      exact add_right_cancel hsum
  simpa only [block, Bool.toNat_true, Bool.toNat_false, add_zero,
    Δ, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hsame

private theorem independent (hi : Isolates h) (F : ℕ → K) (t : ℕ)
    (hd : (Δ^[j] F) t ≠ 0) (c : Bits j → K)
    (hc : ∀ x, (∑ y, c y * F (t + gadgetWeight h x y)) = 0) :
    ∀ y, c y = 0 := by
  induction j generalizing F with
  | zero =>
    intro y
    have hz := hc (fun i => Fin.elim0 i)
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (by
      intro z _ hne
      exact (hne (Subsingleton.elim _ _)).elim)] at hz
    simp only [gadgetWeight, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right hd
  | succ j ih =>
    intro y
    obtain ⟨⟨k,y'⟩,rfl⟩ := (Fin.consEquiv (n := j) (fun _ => Bool)).surjective y
    rw [Function.iterate_succ_apply] at hd
    exact ih (Δ F) hd (fun y => c (cons k y)) (difference_relation hi F t c hc k) y'

end ThreeRank

/-- A nonzero j-th difference forces full column rank on a restriction
of size 3^j by 2^j, over the prime field. -/
theorem three_rank (hg : ThreeRows g) (F : ℕ → Bool) {p j t : ℕ} [Fact p.Prime]
    (h : (Δ^[j] (fun i => ((F i).toNat : ZMod p))) t ≠ 0) :
    ∃ (A : Fin 3 → X) (B : Bool → Y), 2^j ≤
      (Matrix.of fun (x : Fin j → Fin 3) (y : Bits j) =>
        ((Lift (fun a b => g (A a) (B b)) (fun w => F (t+w)) j x y).toNat : ZMod p)).rank := by
  obtain ⟨A,B,hi⟩ := ThreeRank.corners_of_three hg
  let M := Matrix.of fun (x : Fin j → Fin 3) (y : Bits j) =>
    ((Lift (fun a b => g (A a) (B b)) (fun w => F (t+w)) j x y).toNat : ZMod p)
  have hli : LinearIndependent (ZMod p) M.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    refine ThreeRank.independent hi _ t h c ?_
    intro x
    have he := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
    exact he
  refine ⟨A, B, ?_⟩
  change 2^j ≤ M.rank
  rw [← Matrix.finrank_span_range_col, finrank_span_eq_card hli]
  simp [Bits]

end PHCC

/-!
# Exact degree at small error

A nonzero difference of order r+1 gives a submatrix with 2^(r+1)
independent columns. Its 6^(r+1) entries fit inside the reciprocal
pointwise error budget, contradicting the rank cap of 2^r.
-/

namespace PHCC
open Finset

variable {X Y : Type} {n j k r p : ℕ}

/-- A restriction with fewer entries than the reciprocal error has a
single seed correct everywhere, so its exact rank meets the same bound. -/
theorem PRankAt.exact_submatrix [Fintype X] [Fintype Y] [Fact p.Prime]
    {f : X → Y → Bool} (h : PRankAt p r k f)
    {U V : Type} [Fintype U] [Fintype V] (a : U → X) (b : V → Y)
    (hsize : Fintype.card (U × V) < 2^k) :
    (Matrix.of fun u v => ((f (a u) (b v)).toNat : ZMod p)).rank ≤ 2^r := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  let err (w : Ω) (i : U × V) :=
    if P w (a i.1) (b i.2) = ((f (a i.1) (b i.2)).toNat : ZMod p) then 0 else (1:ℕ)
  have hs : (∑ w, 2^k * ∑ i, err w i) ≤ ∑ _ : Ω, Fintype.card (U × V) := by
    rw [← mul_sum, sum_comm, mul_sum]
    have hh := sum_le_sum (s := univ) (fun i : U × V => fun _ =>
      (Nat.mul_le_mul_right _ (le_max_right _ _)).trans (he (a i.1) (b i.2)))
    simpa only [err,sum_const,card_univ,smul_eq_mul,mul_comm] using hh
  obtain ⟨w,_,hw⟩ := exists_le_of_sum_le univ_nonempty hs
  have hzero : ∑ i, err w i = 0 := by
    by_contra hne
    have hpos := Nat.le_mul_of_pos_right (2^k) (Nat.pos_of_ne_zero hne)
    exact hsize.not_ge (hpos.trans hw)
  have hmat : (P w).submatrix a b =
      Matrix.of fun u v => ((f (a u) (b v)).toNat : ZMod p) := by
    ext u v
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (err w i))).mp
      hzero (u,v) (mem_univ _)
    simpa [err] using hz
  rw [← hmat]
  exact ((P w).rank_submatrix_le a b).trans (hP w)

theorem PRankAt.swap [Fintype X] [Fintype Y] [Fact p.Prime]
    {f : X → Y → Bool} (h : PRankAt p r k f) : PRankAt p r k (Function.swap f) := by
  obtain ⟨Ω,hΩ,hne,P,hP,he⟩ := h
  exact ⟨Ω,hΩ,hne,fun w => (P w).transpose,fun w => by
    rw [Matrix.rank_transpose]; exact hP w, fun x y => he y x⟩

/-- Extend a short restricted gadget by t fixed ones and the remaining
fixed zeros, with the two input maps acting independently. -/
private theorem embed_three {t : ℕ} {g : X → Y → Bool}
    (hg : DependsOnBoth g) (A : Fin 3 → X) (B : Bool → Y) (ht : t+j ≤ n) :
    ∃ (a : (Fin j → Fin 3) → Fin n → X) (b : Bits j → Fin n → Y),
      ∀ x y, gadgetWeight g (a x) (b y) =
        t + gadgetWeight (fun i v => g (A i) (B v)) x y := by
  obtain ⟨x,x',y,hxy⟩ := hg.1
  have pair : ∃ u v, g u y = true ∧ g v y = false := by
    cases hx : g x y
    · exact ⟨x',x,by cases hy : g x' y <;> simp_all,hx⟩
    · exact ⟨x,x',hx,by cases hy : g x' y <;> simp_all⟩
  obtain ⟨u,v,hu,hv⟩ := pair
  let E : (Fin t ⊕ Fin j ⊕ Fin (n-(t+j))) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  refine ⟨fun z i => Sum.elim (fun _ => u) (Sum.elim (fun l => A (z l)) (fun _ => v)) (E.symm i),
          fun z i => Sum.elim (fun _ => y) (Sum.elim (fun l => B (z l)) (fun _ => y)) (E.symm i),?_⟩
  intro z w
  unfold gadgetWeight
  rw [← E.sum_comp]
  simp [Fintype.sum_sum_type,hu,hv]

private theorem three_rows_not_xor {g : X → Y → Bool} (hg : ThreeRows g) :
    ¬ IsXorGadget g := by
  obtain ⟨x,y,z,hxy,hxz,hyz⟩ := hg
  rintro ⟨a,b,hab⟩
  have he (i j : X) (h : g i ≠ g j) : a i ≠ a j := by
    intro ha
    apply h
    funext u
    rw [hab,hab,ha]
  exact (show ∀ u v w : Bool, u ≠ v → u ≠ w → v ≠ w → False from by decide)
    (a x) (a y) (a z) (he x y hxy) (he x z hxz) (he y z hyz)

theorem three_not_xor {g : X → Y → Bool}
    (hg : ThreeRows g ∨ ThreeRows (Function.swap g)) : ¬ IsXorGadget g := by
  rcases hg with hg | hg
  · exact three_rows_not_xor hg
  · rintro ⟨a,b,hab⟩
    exact three_rows_not_xor hg ⟨b,a,fun y x => (hab x y).trans (Bool.xor_comm _ _)⟩

/-- Vanishing forward differences on the available interval suffice
for exact degree. A new variable contributes itself times the first
difference of the profile on the remaining variables. -/
private theorem difference_on_set {K : Type} [CommRing K]
    (S : Finset (Fin n)) (G : ℕ → K) (r : ℕ)
    (h : ∀ t, t+(r+1) ≤ S.card → (Δ^[r+1] G) t = 0) :
    Deg r (fun x : Bits n => G (∑ i ∈ S, (x i).toNat)) := by
  induction S using Finset.induction_on generalizing r G with
  | empty => simpa using Deg.mono (Nat.zero_le r) (Deg.const (n:=n) (G 0))
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    cases r with
    | zero =>
      have hall : ∀ t, t ≤ S.card+1 → G t = G 0 := by
        intro t
        induction t with
        | zero => intro; rfl
        | succ t ht =>
          intro hc
          exact (sub_eq_zero.mp (h t hc)).trans (ht (by omega))
      convert Deg.const (n:=n) (G 0) using 1
      funext x
      apply hall
      have hsum := sum_le_card_nsmul (insert i S) (fun j => (x j).toNat) 1
        (fun j _ => by cases x j <;> decide)
      simpa [card_insert_of_notMem hi] using hsum
    | succ r =>
      have hbase := ih G (r+1) (fun t ht => h t (by omega))
      have hdiff := ih (Δ G) r (fun t ht => by
        rw [← Function.iterate_succ_apply]
        exact h t (by omega))
      convert Deg.add hbase (Deg.mul hdiff (Deg.var i)) using 1
      funext x
      rw [sum_insert hi]
      cases x i <;> simp [Δ,Nat.add_comm 1]

theorem deg_of_differences {K : Type} [CommRing K] (G : ℕ → K)
    (h : ∀ t, t+(r+1) ≤ n → (Δ^[r+1] G) t = 0) :
    Deg r (fun x : Bits n => G (∑ i, (x i).toNat)) :=
  difference_on_set univ G r (by simpa)

private theorem size_three (hk : 3*(r+1) ≤ k) :
    Fintype.card ((Fin (r+1) → Fin 3) × Bits (r+1)) < 2^k := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show Fintype.card (Bits (r+1)) = 2^(r+1) by simp [Bits],← mul_pow]
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [Nat.pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero r)

/-- With three distinct columns we can interchange the two players. -/
theorem three_depends {g : X → Y → Bool}
    (hg : ThreeRows g ∨ ThreeRows (Function.swap g)) : DependsOnBoth g := by
  rcases hg with hg | hg
  · exact hg.depends
  obtain ⟨⟨y,y',x,h⟩,⟨z,a,b,h'⟩⟩ := hg.depends
  exact ⟨⟨a,b,z,h'⟩,⟨x,y,y',h⟩⟩

variable [Fintype X] [Fintype Y] [Fact p.Prime]
    {g : X → Y → Bool} {F : ℕ → Bool}

private theorem three_exact_rows
    (h : PRankAt p r k (Lift g F n)) (hg : ThreeRows g) (hk : 3*(r+1) ≤ k) :
    Deg r (fun x : Bits n => ((F (∑ i, (x i).toNat)).toNat : ZMod p)) := by
  apply deg_of_differences (fun z => ((F z).toNat : ZMod p))
  intro t ht
  by_contra hne
  obtain ⟨A,B,hAB⟩ := three_rank hg F (p:=p) (j:=r+1) (t:=t) hne
  obtain ⟨a,b,hab⟩ := embed_three hg.depends A B ht
  have hval (x : Fin (r+1) → Fin 3) (y : Bits (r+1)) :
      Lift g F n (a x) (b y) =
      Lift (fun i v => g (A i) (B v)) (fun w => F (t+w)) (r+1) x y := by
    rw [Lift, hab]; rfl
  have hub := h.exact_submatrix a b (size_three hk)
  simp only [hval] at hub
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self r)).not_ge
    (hAB.trans hub)

/-- If the error exponent is at least three times r+1,
a three-row or three-column gadget forces low exact degree already.
Indeed 6^(r+1) entries can all be made correct by a single seed. -/
theorem PRankAt.three_exact (h : PRankAt p r k (Lift g F n))
    (hg : ThreeRows g ∨ ThreeRows (Function.swap g)) (hk : 3*(r+1) ≤ k) :
    Deg r (fun x : Bits n => ((F (∑ i, (x i).toNat)).toNat : ZMod p)) := by
  rcases hg with hg | hg
  · exact three_exact_rows h hg hk
  · exact three_exact_rows (g:=Function.swap g) (F:=F) h.swap hg hk

end PHCC
