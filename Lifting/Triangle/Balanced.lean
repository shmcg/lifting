module

public import Lifting.Triangle.Simulation
public import Lifting.Index.PromiseColumns
public import Lifting.Index.TripleRows
public import Lifting.Index.MaskTable
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Balanced Index DAG lifting

Use the simultaneous triple-row and masked-column estimates from the
real protocol simulation. The tests now range over vertices of a DAG.
-/
namespace TriangleLift
open Finset Cslib.Communication.Lifting
open scoped Classical
variable {ι Z : Type}

private noncomputable def largeCode : (Fin 4 → Bool) ≃ Fin 16 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    decide)

private noncomputable def smallCode : (Fin 3 → Bool) ≃ Fin 8 :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    decide)

private noncomputable def largeAddress (a : ι × Fin 4 → Bool) (i : ι) : Fin 16 :=
  largeCode fun j => a (i, j)

private noncomputable def translate [DecidableEq ι] (I : Finset ι) (s : ι → Fin 4)
    (w : ι × Fin 4 → Bool) (y : I → BalancedTable (Fin 8)) (b : ι → Probe)
    (i : ι) : BalancedTable (Fin 16) :=
  if h : i ∈ I then broadcastTable largeCode smallCode (s i) (fun d => w (i, d)) (y ⟨i, h⟩)
  else maskTable largeCode (b i)

private theorem translate_correct [DecidableEq ι] (I : Finset ι) (s : ι → Fin 4)
    (w : ι × Fin 4 → Bool) (x : I → Fin 8) (y : I → BalancedTable (Fin 8))
    (z : ι → Bool) (hz : ∀ i : I, z i = decide (x i ∈ (y i).val))
    (a r : ι × Fin 4 → Bool) (b : ι → Probe)
    (hin : ∀ (i : I) (d : Fin 3), a (i.val, (s i.val).succAbove d) =
      (w (i.val, (s i.val).succAbove d) ^^ smallCode.symm (x i) d))
    (hout : ∀ i ∉ I, ∀ d, a (i, d) = r (i, d))
    (hread : ∀ i, (maskRead ((b i).1, (b i).2.1) (fun j => r (i, j)) ^^ (b i).2.2) = z i)
    (i : ι) : decide (largeAddress a i ∈ (translate I s w y b i).val) = z i := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, largeAddress, translate]
  by_cases hi : i ∈ I
  · have h : (fun d => w (i, (s i).succAbove d) ^^ a (i, (s i).succAbove d)) =
        smallCode.symm (x ⟨i, hi⟩) := by
      funext d
      simp [hin ⟨i, hi⟩ d]
    rw [dite_eq_left hi, mem_broadcastTable, h, smallCode.apply_symm_apply]
    rw [show z i = _ from hz ⟨i, hi⟩, decide_eq_true_eq]
  · rw [dite_eq_right hi, mem_maskTable]
    simp only [hout i hi, hread]

/-- The logical relation is unchanged on the two sides of the simulation. -/
def balanced (m : ℕ) (R : (ι → Bool) → Z → Prop)
    (x : ι → Fin m) (y : ι → BalancedTable (Fin m)) : Z → Prop :=
  R (fun i => decide (x i ∈ (y i).val))

variable [Fintype ι] [DecidableEq ι]

private abbrev Rows (ι : Type) (c : ℕ) := (ι × Fin 4 → Bool) × Fin (2 ^ (210 * c))
private abbrev Columns (ι : Type) :=
  ((ι → Probe) → ι → BalancedTable (Fin 16)) × (ι → Probe)

private def expanded (c : ℕ) (R : (ι → Bool) → Z → Prop)
    (x : Rows ι c) (y : Columns ι) : Z → Prop :=
  balanced 16 R (largeAddress x.1) (y.1 y.2)

/-- An answer must work for *every* completion away from the public
coordinate set, which is fixed before the input is known. -/
def completions (R : (ι → Bool) → Z → Prop) (I : Finset ι)
    (x : I → Fin 8) (y : I → BalancedTable (Fin 8)) (z : Z) : Prop :=
  ∀ target : ι → Bool, (∀ i : I, target i = decide (x i ∈ (y i).val)) → R target z

private theorem representatives16 (R : (ι → Bool) → Z → Prop) {c : ℕ} (hc : 1 ≤ c) :
    Representatives (U := fun I : Finset ι => I → Fin 8)
      (W := fun I : Finset ι => I → BalancedTable (Fin 8))
      (expanded c R) (completions R) (fun I => I.card * 3 + 1 ≤ 2^(2833*c)) c := by
  intro L H hl hL hH
  obtain ⟨I, s, w, hcost, hrows⟩ := exists_triple_rows hc rfl L H hl hL hH
  let bits (x : I → Fin 8) (v : I × Fin 3) := smallCode.symm (x v.1) v.2
  choose k S hs using fun x => hrows (bits x)
  let tables (l : Fin (I.card * 3 + 1)) (y : I → BalancedTable (Fin 8)) :=
    translate I (s l) (w l) (fun i => y i)
  have hn := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hcost
  refine ⟨I, _, k, S, fun l y => probeColumns (tables l y), hn, hn,
    fun x => card_pos.mp (hs x).1, fun l y => card_pos.mp (card_probeColumns_pos _),
    fun x => (hs x).2.1, ?_⟩
  intro x y T hT hd W hw hwc z hz target ht
  obtain ⟨f,hf,hsmall,hsupp⟩ := (hs x).2.2 T hT hd
  let table := tables (k x) y
  obtain ⟨r,b,hfpos,hb,hprobe⟩ := exists_mask_hit f hf table W hw hwc hsmall target
  obtain ⟨a,ha,hin,hout⟩ := hsupp r hfpos
  have eq := translate_correct I (s (k x)) (w (k x)) (fun i => x i) (fun i => y i)
    target ht a.1 r b hin hout hprobe
  have good : R (fun i => decide (largeAddress a.1 i ∈ (table b i).val)) z :=
    hz a ha (table,b) hb
  have e : (fun i => decide (largeAddress a.1 i ∈ (table b i).val)) = target := funext eq
  rw [e] at good
  exact good

/-- The answer names an original vertex, one threshold and a valid
output on that entire triangle. The threshold cuts out a fixed rectangle
inside the triangle that realizes the prescribed string. -/
def realized {R : (ι → Bool) → Z → Prop} {s : ℕ}
    (P : TriangleDAG (balanced 16 R) s) (target : ι → Bool) (a : Fin s × ℝ × Z) : Prop :=
  (∀ p q, P.b a.1 q ≤ P.a a.1 p → balanced 16 R p q a.2.2) ∧
  ∃ p q, a.2.1 ≤ P.a a.1 p ∧ P.b a.1 q ≤ a.2.1 ∧
    (fun i => decide (p i ∈ (q i).val)) = target

/-- One public coordinate set for all vertices. At each simulated sink,
one rectangle realizes all completions for all inputs at that sink. -/
theorem balanced16_supported {R : (ι → Bool) → Z → Prop} {s c : ℕ}
    (P : TriangleDAG (balanced 16 R) s) (hc : 1 ≤ c) (hs : s ≤ 2^c) :
    ∃ I : Finset ι, I.card * 3 + 1 ≤ 2^(2833*c) ∧
      RectDAG (completions (realized P) I) (2^(6090*c)) := by
  have : Nonempty (Fin s × ℝ × Z) := by
    rcases P.step ⟨0, by have := P.root.isLt; omega⟩ with ⟨z,_⟩|⟨u,w,hu,_⟩
    · exact ⟨P.root,0,z⟩
    · exact (Nat.not_lt_zero _ hu).elim
  let D : TriangleDAG (expanded c R) s := {
    a := fun v x => P.a v (largeAddress x.1)
    b := fun v y => P.b v (y.1 y.2)
    root := P.root
    row := fun _ => P.row _
    col := fun _ => P.col _
    step := by
      intro v
      rcases P.step v with ⟨z,h⟩|⟨i,k,hi,hk,h⟩
      · exact .inl ⟨z,fun _ _ => h _ _⟩
      · exact .inr ⟨i,k,hi,hk,fun _ _ => h _ _⟩ }
  refine simulate D hc hs ?_ (representatives16 (realized P) hc) ?_
  · unfold Rows
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.dvd_mul_left _ _
  intro v z hz t
  refine ⟨(v,t,z),?_⟩
  intro p q hp hq
  refine ⟨?_,largeAddress p.1,q.1 q.2,hp,hq,rfl⟩
  intro x y
  let a : Rows ι c := (fun i => largeCode.symm (x i.1) i.2, ⟨0, by positivity⟩)
  let b : Columns ι := (fun _ => y,fun _ => (false,0,false))
  have he : largeAddress a.1 = x := by
    funext i
    exact largeCode.apply_symm_apply (x i)
  change P.b v y ≤ P.a v x → balanced 16 R x y z
  rw [← he]
  exact hz a b

/-- Constant-factor loss in log size for the original relation. -/
theorem balanced16_to_8 {R : (ι → Bool) → Z → Prop} {s c : ℕ}
    (P : TriangleDAG (balanced 16 R) s) (hc : 1 ≤ c) (hs : s ≤ 2^c) :
    RectDAG (balanced 8 R) (2^(6090*c)) := by
  obtain ⟨I,_,D⟩ := balanced16_supported P hc hs
  refine D.pull (fun x i => x i.val) (fun y i => y i.val) ?_
  intro B a ha
  refine ⟨a.2.2,?_⟩
  intro x y h
  obtain ⟨valid,p,q,hp,hq,he⟩ := ha _ _ h (fun i => decide (x i ∈ (y i).val)) (fun _ => rfl)
  have good := valid p q (hq.trans hp)
  unfold balanced at good ⊢
  rwa [he] at good

/-- Expose the representative guarantee without exposing the auxiliary
tags, encodings or column probes. The two maps locally decode a tagged
input of the 16-address lift. -/
theorem balanced16_representatives (R : (ι → Bool) → Z → Prop) {c : ℕ} (hc : 1 ≤ c) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : DecidableEq X)
      (f : X → ι → Fin 16) (g : Y → ι → BalancedTable (Fin 16)),
      2^(210*c) ∣ Fintype.card X ∧
      Representatives (U := fun I : Finset ι => I → Fin 8)
        (W := fun I : Finset ι => I → BalancedTable (Fin 8))
        (fun x y => balanced 16 R (f x) (g y)) (completions R)
        (fun I => I.card * 3 + 1 ≤ 2^(2833*c)) c := by
  refine ⟨Rows ι c, Columns ι, inferInstance, inferInstance, fun x => largeAddress x.1,
    fun y => y.1 y.2, ?_, representatives16 R hc⟩
  unfold Rows
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.dvd_mul_left _ _

end TriangleLift
