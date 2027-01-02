import Lifting.Strengthening.CliqueModel

/-! The actual graph, cut edges, and integral clique optimum. An edge of
the cut has a canonical orientation, from its true endpoint to its false
endpoint, so it is counted exactly once. -/
noncomputable section
namespace CliqueLP
open Finset Balanced
open scoped Classical

variable {n : ℕ}

abbrev Vertex (n : ℕ) := Fin n × V

lemma vertex_card (n : ℕ) : Fintype.card (Vertex n) = 4*n := by
  simp [Vertex,V,mul_comm]

def vertex (x : Choice n) (i : Fin n) : Vertex n := (i,x i)

/-- The selected vertices induce the complete graph. All others are isolated. -/
def Adj (x : Choice n) (v w : Vertex n) :=
  v.1 ≠ w.1 ∧ v.2 = x v.1 ∧ w.2 = x w.1

def crossing (x : Choice n) (y : Cut n) : Finset (Vertex n × Vertex n) :=
  univ.filter (fun e => Adj x e.1 e.2 ∧ y e.1.1 e.1.2 = true ∧ y e.2.1 e.2.2 = false)

lemma crossing_card (x : Choice n) (y : Cut n) :
    (crossing x y).card =
      (univ.filter (fun i => selected x y i = true)).card *
      (univ.filter (fun i => selected x y i = false)).card := by
  rw [← card_product]
  symm
  refine card_bij (fun p _ => (vertex x p.1,vertex x p.2)) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [mem_product,mem_filter,mem_univ,true_and] at hp
    have hij : i ≠ j := by
      intro h; subst j
      exact (by decide : true ≠ false) (hp.1.symm.trans hp.2)
    exact mem_filter.mpr ⟨mem_univ _, ⟨hij,rfl,rfl⟩,hp⟩
  · intro p _ q _ h
    exact congrArg (fun e : Vertex n × Vertex n => (e.1.1,e.2.1)) h
  · rintro ⟨⟨i,v⟩,⟨j,w⟩⟩ hp
    have h : (i ≠ j ∧ v = x i ∧ w = x j) ∧ y i v = true ∧ y j w = false :=
      (mem_filter.mp hp).2
    obtain ⟨⟨_,rfl,rfl⟩,hi,hj⟩ := h
    exact ⟨(i,j),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,
      mem_filter.mpr ⟨mem_univ _,hj⟩⟩,rfl⟩

/-- The analytic objective is exactly the number of crossing clique edges. -/
theorem value_eq_edges (x : Choice n) (y : Cut n) :
    value x y = (crossing x y).card := by
  rw [value,sum_signs,crossing_card,Nat.cast_mul]
  have h : (univ.filter (fun i => selected x y i = true)).card +
      (univ.filter (fun i => selected x y i = false)).card = n := by
    simpa using card_filter_add_card_filter_not (s := univ) (fun i => selected x y i = true)
  have h' : ((univ.filter (fun i => selected x y i = true)).card:ℝ) +
      (univ.filter (fun i => selected x y i = false)).card = n := by exact_mod_cast h
  rw [← h']
  ring

theorem cap_eq_floor (n : ℕ) (a : ℝ) : cap n a = ↑(n^2 / 4 : ℕ) + a := by
  have he : n^2 = 4 * ((n/2) * (n/2+n%2)) + n%2 := by
    calc
      n^2 = (n%2 + 2*(n/2))^2 := by rw [Nat.mod_add_div]
      _ = _ := by
        rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h|h <;> rw [h] <;> ring
  have h : n^2 = 4*(n^2/4) + n%2 := by omega
  have h' : (n:ℝ)^2 = 4*↑(n^2/4 : ℕ) + ↑(n%2) := by exact_mod_cast h
  rw [cap,h']
  ring

/-- Both parities, including the degenerate n = 0 and n = 1 cases. -/
theorem integral_optimum (x : Choice n) :
    IsGreatest (Set.range (fun y => ((crossing x y).card : ℝ))) (↑(n^2/4 : ℕ) : ℝ) := by
  have hcap : cap n 0 = ↑(n^2/4 : ℕ) := by rw [cap_eq_floor,add_zero]
  constructor
  · obtain ⟨s,_,hs⟩ := exists_subset_card_eq
      (show n/2 ≤ (univ : Finset (Fin n)).card by simp; omega)
    let y : Cut n := fun i _ => decide (i ∈ s)
    have hf : univ.filter (fun i => selected x y i = true) = s := by
      ext i; simp [selected,y]
    have hg : (n:ℝ) - 2 * ↑(n/2 : ℕ) = ↑(n%2) := by
      have h : (↑(n%2) : ℝ) + 2 * ↑(n/2 : ℕ) = n := by exact_mod_cast Nat.mod_add_div n 2
      linarith
    refine ⟨y,?_⟩
    dsimp only
    rw [← value_eq_edges,← hcap,value,sum_signs,hf,hs,hg,cap]
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h|h <;> rw [h] <;> norm_num
  · rintro _ ⟨y,rfl⟩
    dsimp only
    rw [← value_eq_edges,← hcap]
    have h := slack_nonneg (a:=0) le_rfl (selected x y)
    rw [slack_eq] at h
    linarith

end CliqueLP
