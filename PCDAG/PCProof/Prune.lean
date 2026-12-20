import PCProof.Basic

/-!
# Pruning rectangle DAGs

A small cover of the exceptional pairs for every table set suffices for a single
restriction which works at every vertex. The table set for vertex v is frozen
just before its own cover is removed. Vertices are processed in increasing
topological order (sinks first).
-/

namespace PCL

noncomputable section

namespace Pruning

variable {X Y : Type} [Fintype X] [Fintype Y]

private theorem vol_union_le (S T : Set X) : vol (S ∪ T) ≤ vol S + vol T := by
  unfold vol
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_union_le S T

/-- Cumulative excluded selectors and tables after the first n vertices. -/
def excludeAt {s : ℕ} (B : Fin s → Set Y) (f : Set Y → Set X × Set Y) :
    ℕ → Set X × Set Y
  | 0 => (∅, ∅)
  | n+1 =>
    let old := excludeAt B f n
    if h : n < s then
      let new := f (B ⟨n,h⟩ \ old.2)
      (old.1 ∪ new.1, old.2 ∪ new.2)
    else old

variable {s : ℕ} (B : Fin s → Set Y) (f : Set Y → Set X × Set Y)

omit [Fintype X] [Fintype Y] in
theorem exclude_succ (v : Fin s) :
    excludeAt B f (v.val + 1) =
      ((excludeAt B f v.val).1 ∪ (f (B v \ (excludeAt B f v.val).2)).1,
       (excludeAt B f v.val).2 ∪ (f (B v \ (excludeAt B f v.val).2)).2) := by
  rw [excludeAt]
  simp [v.isLt]

omit [Fintype X] [Fintype Y] in
theorem exclude_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) :
    (excludeAt B f i).1 ⊆ (excludeAt B f j).1 ∧
    (excludeAt B f i).2 ⊆ (excludeAt B f j).2 := by
  induction h with
  | refl => exact ⟨fun _ a => a, fun _ a => a⟩
  | @step j h ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    rw [exclude_succ B f ⟨j,hj⟩]
    exact ⟨fun _ a => Or.inl (ha a), fun _ a => Or.inl (hb a)⟩

theorem exclude_vol {e : ℝ} (h : ∀ T, vol (f T).1 ≤ e ∧ vol (f T).2 ≤ e)
    (n : ℕ) (hn : n ≤ s) :
    vol (excludeAt B f n).1 ≤ (n : ℝ) * e ∧ vol (excludeAt B f n).2 ≤ (n : ℝ) * e := by
  induction n with
  | zero => simp [excludeAt, vol]
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    obtain ⟨hc,hd⟩ := h (B ⟨n,hn⟩ \ (excludeAt B f n).2)
    rw [exclude_succ B f ⟨n,hn⟩, Nat.cast_succ, add_mul, one_mul]
    exact ⟨(vol_union_le _ _).trans (add_le_add ha hc),
           (vol_union_le _ _).trans (add_le_add hb hd)⟩

variable {J : Type} {m : ℕ}

theorem exists_out [Nonempty X] {S : Set X} (h : vol S < 1) : ∃ x, x ∉ S := by
  by_contra! he
  rw [Set.eq_univ_of_forall he] at h
  have hp : 0 < (Fintype.card X : ℝ) := by positivity
  simp [vol, Nat.card_eq_fintype_card, hp.ne'] at h

/-- Every projection fiber survives the total deletion. We use the injective
encoding of a table by the patched table and its former selected bits. -/
theorem survives [Fintype J] [DecidableEq J] [NeZero m] (g : J → Fin m) (z : J → Bool)
    (S : Set (J → Fin m → Bool)) (h : vol S * 2 ^ Fintype.card J < 1) :
    ∃ y, y ∉ S ∧ (fun i => y i (g i)) = z := by
  classical
  by_contra! hbad
  let patch := fun (y : J → Fin m → Bool) i j => if j = g i then z i else y i j
  have hp (y : J → Fin m → Bool) : patch y ∈ S := by
    by_contra h'
    apply hbad (patch y) h'
    funext i
    simp [patch]
  let enc : (J → Fin m → Bool) → S × (J → Bool) :=
    fun y => (⟨patch y, hp y⟩, fun i => y i (g i))
  have hi : Function.Injective enc := by
    intro y y' hy
    have h₁ : patch y = patch y' := congrArg (fun c => c.1.val) hy
    have h₂ : (fun i => y i (g i)) = (fun i => y' i (g i)) := congrArg Prod.snd hy
    funext i j
    by_cases he : j = g i
    · subst j
      exact congrFun h₂ i
    · simpa [patch,he] using congrFun (congrFun h₁ i) j
  have hcard := Fintype.card_le_of_injective enc hi
  have hJ : Fintype.card (J → Bool) = 2 ^ Fintype.card J := by simp
  rw [Fintype.card_prod, hJ] at hcard
  have hpos : 0 < (Fintype.card (J → Fin m → Bool) : ℝ) := by positivity
  unfold vol at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ hpos, one_mul] at h
  have h' : S.ncard * 2 ^ Fintype.card J < Fintype.card (J → Fin m → Bool) := by
    exact_mod_cast h
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h'
  exact (not_lt_of_ge hcard) h'

def thin (r : ℕ) (g : J → Fin m) (T : Set (J → Fin m → Bool)) : Set (J → Bool) :=
  {z | ∃ S : Finset J, S.card ≤ r ∧ ∀ w : J → Bool, (∀ i ∈ S, w i = z i) →
    ∃ y ∈ T, (fun i => y i (g i)) = w}

theorem mem_thin {r : ℕ} {g : J → Fin m} {T : Set (J → Fin m → Bool)}
    {z : J → Bool} (h : z ∈ thin r g T) :
    ∃ y ∈ T, (fun i => y i (g i)) = z := by
  obtain ⟨S,_,hs⟩ := h
  exact hs z (fun _ _ => rfl)

theorem thin_width {r : ℕ} {g : J → Fin m} {T : Set (J → Fin m → Bool)}
    {z : J → Bool} (h : z ∈ thin r g T) :
    ∃ S : Finset J, S.card ≤ r ∧ ∀ w : J → Bool, (∀ i ∈ S, w i = z i) → w ∈ thin r g T := by
  obtain ⟨S,hc,hs⟩ := h
  refine ⟨S,hc,fun w hw => ⟨S,hc,fun u hu => hs u ?_⟩⟩
  exact fun i hi => (hu i hi).trans (hw i hi)

/-- Thin all the table sets simultaneously. A point in the resulting set at
vertex v has a representative that projects correctly at every earlier vertex. -/
theorem thin_all [Fintype J] [DecidableEq J] [NeZero m]
    {r : ℕ} {e : ℝ} (B : Fin s → Set (J → Fin m → Bool))
    (he : (s : ℝ) * e * 2 ^ Fintype.card J < 1)
    (hc : ∀ T : Set (J → Fin m → Bool),
      ∃ X : Set (J → Fin m), ∃ Y : Set (J → Fin m → Bool),
      (∀ g y, Bad r T g y → g ∈ X ∨ y ∈ Y) ∧ vol X ≤ e ∧ vol Y ≤ e) :
    ∃ g : J → Fin m, ∃ C : Fin s → Set (J → Bool),
      (∀ v, B v = Set.univ → C v = Set.univ) ∧
      (∀ v z, z ∈ C v → ∃ S : Finset J, S.card ≤ r ∧
        ∀ w : J → Bool, (∀ i ∈ S, w i = z i) → w ∈ C v) ∧
      (∀ v z, z ∈ C v → ∃ y ∈ B v, (fun i => y i (g i)) = z ∧
        ∀ u < v, y ∈ B u → z ∈ C u) := by
  classical
  have hh : ∀ T : Set (J → Fin m → Bool),
      ∃ L : Set (J → Fin m) × Set (J → Fin m → Bool),
      (∀ g y, Bad r T g y → g ∈ L.1 ∨ y ∈ L.2) ∧ vol L.1 ≤ e ∧ vol L.2 ≤ e := by
    intro T
    obtain ⟨X,Y,h⟩ := hc T
    exact ⟨(X,Y),h⟩
  let pick := fun T => Classical.choose (hh T)
  have hp (T) : (∀ g y, Bad r T g y → g ∈ (pick T).1 ∨ y ∈ (pick T).2) ∧
      vol (pick T).1 ≤ e ∧ vol (pick T).2 ≤ e := Classical.choose_spec (hh T)
  obtain ⟨hx,hy⟩ := exclude_vol B pick (fun T => (hp T).2) s le_rfl
  have hpow : (1:ℝ) ≤ 2 ^ Fintype.card J := one_le_pow₀ (by norm_num)
  have hgsmall : vol (excludeAt B pick s).1 < 1 := by
    by_contra! h
    exact not_lt.mpr (one_le_mul_of_one_le_of_one_le (h.trans hx) hpow) he
  obtain ⟨g,hg⟩ := exists_out hgsmall
  let W := fun v : Fin s => B v \ (excludeAt B pick v.val).2
  refine ⟨g,fun v => thin r g (W v),?_,fun _ _ hz => thin_width hz,?_⟩
  · intro v hv
    apply Set.eq_univ_of_forall
    intro z
    refine ⟨∅,Nat.zero_le _,?_⟩
    intro w _
    have hs : vol (excludeAt B pick s).2 * 2 ^ Fintype.card J < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hy (by positivity)) he
    obtain ⟨y,hym,hyw⟩ := survives g w _ hs
    exact ⟨y,⟨hv.symm ▸ Set.mem_univ y,fun h =>
      hym ((exclude_mono B pick v.isLt.le le_rfl).2 h)⟩,hyw⟩
  · intro v z hz
    obtain ⟨y,⟨hyv,hprev⟩,rfl⟩ := mem_thin hz
    refine ⟨y,hyv,rfl,?_⟩
    intro u huv hyu
    have hu : u.val + 1 ≤ v.val := huv
    have hyg : y ∉ (excludeAt B pick (u.val + 1)).2 :=
      fun h => hprev ((exclude_mono B pick hu v.isLt.le).2 h)
    have hgg : g ∉ (excludeAt B pick (u.val + 1)).1 :=
      fun h => hg ((exclude_mono B pick u.isLt le_rfl).1 h)
    rw [exclude_succ B pick u] at hyg hgg
    by_contra hbad
    rcases (hp (W u)).1 g y ⟨⟨hyu,fun h => hyg (Or.inl h)⟩,hbad⟩ with gx | yy
    · exact hgg (Or.inr gx)
    · exact hyg (Or.inr yy)

end Pruning

open Pruning

/-- Restrict to k addresses, preserving size and all covers. In the new DAG,
each table point belongs to a subcube in the same table set fixing ≤ r bits. -/
theorem prune {I Z : Type} [Fintype I] [DecidableEq I] {s k m r : ℕ} [NeZero m]
    {R : (I → Bool) → Z → Prop}
    (D : RectDAG (I → Fin k × Fin m) (I → Fin k × Fin m → Bool) Z
      (fun x y => R (fun i => y i (x i))) s)
    {e : ℝ} (he : (s:ℝ) * e * 2 ^ Fintype.card (I × Fin k) < 1)
    (hc : ∀ B : Set (I × Fin k → Fin m → Bool),
      ∃ X : Set (I × Fin k → Fin m), ∃ Y : Set (I × Fin k → Fin m → Bool),
      (∀ g y, Bad r B g y → g ∈ X ∨ y ∈ Y) ∧ vol X ≤ e ∧ vol Y ≤ e) :
    ∃ D' : RectDAG (I → Fin k) (I × Fin k → Bool) Z
        (fun x u => R (fun i => u (i,x i))) s,
      ∀ v z, z ∈ D'.B v → ∃ S : Finset (I × Fin k), S.card ≤ r ∧
        ∀ w : I × Fin k → Bool, (∀ i ∈ S, w i = z i) → w ∈ D'.B v := by
  let tab := fun (y : I × Fin k → Fin m → Bool) (i : I) (a : Fin k × Fin m) =>
    y (i,a.1) a.2
  let B := fun v => tab ⁻¹' D.B v
  obtain ⟨g,C,hfull,hwidth,hlive⟩ := thin_all B he hc
  let embed := fun (x : I → Fin k) i => (x i, g (i,x i))
  refine ⟨⟨(fun v => embed ⁻¹' D.A v), C, D.root, ?_, ?_, ?_⟩,hwidth⟩
  · change embed ⁻¹' D.A D.root = Set.univ
    rw [D.rootA]
    rfl
  · apply hfull
    unfold B
    rw [D.rootB]
    rfl
  · intro v
    rcases D.step v with ⟨a,ha⟩ | ⟨u,w,hu,hw,h⟩
    · refine Or.inl ⟨a,?_⟩
      intro x hx z hz
      obtain ⟨y,hy,rfl,_⟩ := hlive v z hz
      exact ha (embed x) hx (tab y) hy
    · refine Or.inr ⟨u,w,hu,hw,?_⟩
      intro x hx z hz
      obtain ⟨y,hy,_,hprev⟩ := hlive v z hz
      rcases h (embed x) hx (tab y) hy with ⟨hx',hy'⟩ | ⟨hx',hy'⟩
      · exact Or.inl ⟨hx',hprev u hu hy'⟩
      · exact Or.inr ⟨hx',hprev w hw hy'⟩

end
end PCL
