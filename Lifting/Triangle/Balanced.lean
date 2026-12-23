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

private theorem representatives16 (R : (ι → Bool) → Z → Prop) {c : ℕ} (hc : 1 ≤ c) :
    Representatives (expanded c R) (balanced 8 R) c := by
  intro L H hl hL hH
  obtain ⟨I, s, w, hcost, hrows⟩ := exists_triple_rows hc rfl L H hl hL hH
  let bits (x : ι → Fin 8) (v : I × Fin 3) := smallCode.symm (x v.1) v.2
  choose k S hs using fun x => hrows (bits x)
  let tables (l : Fin (I.card * 3 + 1)) (y : ι → BalancedTable (Fin 8)) :=
    translate I (s l) (w l) (fun i => y i)
  refine ⟨_, k, S, fun l y => probeColumns (tables l y),
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hcost,
    fun x => card_pos.mp (hs x).1, fun l y => card_pos.mp (card_probeColumns_pos _),
    fun x => (hs x).2.1, ?_⟩
  intro x y T hT hd W hw hwc z hz
  obtain ⟨f,hf,hsmall,hsupp⟩ := (hs x).2.2 T hT hd
  let target (i : ι) := decide (x i ∈ (y i).val)
  let table := tables (k x) y
  obtain ⟨r,b,hfpos,hb,hprobe⟩ := exists_mask_hit f hf table W hw hwc hsmall target
  obtain ⟨a,ha,hin,hout⟩ := hsupp r hfpos
  have eq := translate_correct I (s (k x)) (w (k x)) (fun i => x i) (fun i => y i)
    target (fun _ => rfl) a.1 r b hin hout hprobe
  have good : R (fun i => decide (largeAddress a.1 i ∈ (table b i).val)) z :=
    hz a ha (table,b) hb
  have e : (fun i => decide (largeAddress a.1 i ∈ (table b i).val)) = target := funext eq
  rw [e] at good
  exact good

/-- Constant-factor loss in log size. Padding the rows gives exact divisibility
for the buckets. Columns remember their probe vector as well as their table. -/
theorem balanced16_to_8 {R : (ι → Bool) → Z → Prop} {s c : ℕ}
    (P : TriangleDAG (balanced 16 R) s) (hc : 1 ≤ c) (hs : s ≤ 2^c) :
    RectDAG (balanced 8 R) (2^(6090*c)) := by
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
  apply simulate D hc hs _ (representatives16 R hc)
  unfold Rows
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.dvd_mul_left _ _

end TriangleLift
