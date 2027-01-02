module

public import Lifting.PHCC.Degree
public import Lifting.PHCC.Lower
public import Lifting.PHCC.Synthesis

@[expose] public section

/-! Lower bounds for pointwise approximants via the same rank obstruction.
The ambient parameter n need not equal the number N(n) of gadget uses. -/
namespace PHCC
open Filter
variable {X Y : Type} [Fintype X] [Fintype Y] {p s : ℕ} {g : X → Y → Bool}

def ListApprox (K : Type) [Field K] [DecidableEq K]
    {U V : Type} [Fintype U] [Fintype V] (f : U → V → Bool) (k B : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (r : I → U) (c : I → V), ∃ A : Matrix U V K,
    A.rank ≤ 2^B ∧ 2^k * (∑ i, if A (r i) (c i) = ((f (r i) (c i)).toNat : K)
      then 0 else 1) ≤ Fintype.card I

theorem period_of_lists (hg : DependsOnBoth g) (hs : s = 1 ∨ s = 2)
    (hx : s = 2 ↔ IsXorGadget g) (hp : p.Prime) (geo : Geometry p)
    (N : ℕ → ℕ) (F : ℕ → ℕ → Bool) (B : ℕ → ℕ) (hB : PL B)
    (h : ∀ (K : Type) [Field K] [DecidableEq K] [CharP K p], ∀ᶠ n in atTop,
      ListApprox K (Lift g (F n) (N n)) (Nat.log 2 n + 2 + 32) (B n)) :
    ∃ u a : ℕ → ℕ, PL u ∧ PL (fun n => p^(a n)) ∧
      ∀ᶠ n in atTop, Central (F n) (N n) (u n) (s*p^(a n)) := by
  classical
  obtain ⟨K,hK,halg,hchar,hprice⟩ := geo
  let _ : Fact p.Prime := ⟨hp⟩
  let l := fun n => Nat.log 2 n + 2 + B n + 8
  let m := fun n => (l n)^2
  have hm : PL m := ((PL.base.add hB).add (PL.const 8)).pow 2
  choose a ha using fun n => prime_cover p (m n) hp
  have hq : PL (fun n => p^(a n)) :=
    ((PL.const p).mul (hm.add (PL.const 1))).mono (Eventually.of_forall fun n => (ha n).2)
  refine ⟨_,a,(PL.const 5).mul hm,hq,?_⟩
  obtain ⟨t,e,ht,he,hpad⟩ := gadget_padded_reduction g hg
  have hts : t = s := by have := he.trans hx.symm; omega
  subst t
  filter_upwards [hm.small,h K] with n hn hlist
  by_cases hsize : 2*m n ≤ N n
  · have hw : m n + 1 ≤ 2^(Nat.log 2 n + 2) :=
      (Nat.succ_le_of_lt (hn.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hlarge : 64 ≤ m n :=
      Nat.pow_le_pow_left (show 8 ≤ l n by unfold l; omega) 2
    apply undo_orient (e:=e)
    apply period_of_approximants (K:=K) (B:=B n) (p:=p) (l:=l n)
      _ (hprice (m n) hlarge) rfl hlarge hw (by unfold l; omega) hs (ha n).1
    intro j hj hj'
    obtain ⟨A,C,hac⟩ := hpad (m n) (N n) j (by omega) (by omega)
    obtain ⟨D,hr,herr⟩ := hlist (fun w : Bits (m n) × Bits (m n) => A w.1) (fun w => C w.2)
    refine ⟨D.submatrix A C,(D.rank_submatrix_le A C).trans hr,?_⟩
    have hval (x y : Bits (m n)) : orient (F n) (N n) e (j+s*bitOverlap x y) =
        Lift g (F n) (N n) (A x) (C y) := by rw [← hac x y,lift_flipped]
    simpa only [wrong,Matrix.submatrix_apply,hval] using herr
  · intro j h₁ h₂; omega

def AtDegree (N : ℕ → ℕ) (F : ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  ∃ d : ℕ → ℕ, PL d ∧ ∀ᶠ n in atTop,
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Bits (N n) → ZMod p),
      (∀ w, Deg (d n) (P w)) ∧ ∀ z, 3 * (∑ w, if P w z =
        ((queryLift (F n) (N n) z).toNat : ZMod p) then 0 else 1) ≤ Fintype.card Ω

def AtQuery (N : ℕ → ℕ) (F : ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  ∃ (d : ℕ) (b : ℕ → ℕ), PL b ∧ ∀ᶠ n in atTop,
    QC p (2^(b n)) d (queryLift (F n) (N n))

theorem degree_necessary_at (hp : p.Prime) (geo : Geometry p)
    {N : ℕ → ℕ} {F : ℕ → ℕ → Bool} (hN : ∀ n, N n ≤ n)
    (h : AtDegree N F p) : AtPeriod N F p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,hd,hP⟩ := h
  have hD := ((PL.const 108).mul (((PL.base.add (PL.const 32)).add (PL.const 1)).pow 2)).mul hd
  obtain ⟨B,hB,hbound⟩ := hD.exponential 0
  have hres := period_of_lists and_dep (.inl rfl) and_type hp geo N F B hB (by
    intro K _ _ _
    filter_upwards [hP,hbound] with n hn hb
    obtain ⟨Ω,hf,hnon,P,hG,he⟩ := hn
    intro I _ r c
    obtain ⟨A,hr,herr⟩ := degree_sim K p (f:=queryLift (F n) (N n)) P hG he
      (Nat.log 2 n + 2 + 32) r c
    refine ⟨A,hr.trans ((Nat.pow_le_pow_left ?_ _).trans hb),herr⟩
    have := hN n
    omega)
  simpa only [AtPeriod,one_mul] using hres

theorem query_of_period_at (hp : p.Prime) {N : ℕ → ℕ} {F : ℕ → ℕ → Bool}
    (hN : ∀ n, N n ≤ n) (h : AtPeriod N F p) : AtQuery N F p := by
  obtain ⟨u,a,hu,ha,hc⟩ := h
  obtain ⟨b,hb,hw⟩ := ((hu.add ha).add (PL.const 2)).exponential p
  refine ⟨24,b,hb,?_⟩
  filter_upwards [hc,hw] with n h1 h2
  apply (qc_upper (F n) (p:=p) (.inr ⟨hp,a n,rfl⟩) h1).widen
  exact (Nat.pow_le_pow_left (by have := hN n; omega) _).trans h2

theorem degree_necessary (hp : p.Prime) (geo : Geometry p) {F : ℕ → ℕ → Bool}
    (h : PLDegree p F) : PrimePeriod F 1 p := by
  have hh := degree_necessary_at hp geo (N:=id) (F:=F) (fun _ => le_rfl) h
  simpa only [PrimePeriod,AtPeriod,id_eq,one_mul] using hh

end PHCC
