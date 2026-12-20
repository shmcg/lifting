import PCProof.WalshCircuit

/-!
# A canonical arithmetic numbering for the explicit binary span predicate

Number vertices by their two binary words, then address tuples in base q.
At a vertex each of the eight moves has one outgoing and one incoming slot.
For a loop both slots are unused and receive digit zero. A vertex always gets
a block of q^16 input bits. The predicate ignores unused positions.
-/

namespace PCL.Walsh
open Finset SpanGame

variable {n q L : ℕ}

abbrev Slot := Act × Bool

def slotArc (v : V n) (s : Slot) : Arc n :=
  (s.1, if s.2 then v else move s.1 v)

lemma slot_complete (v : V n) (e : Arc n) (he : e ∈ incident n v) :
    ∃ s, slotArc v s = e := by
  rcases e with ⟨a,w⟩
  rcases (mem_filter.mp he).2.2 with h|h
  · exact ⟨(a,true),Prod.ext rfl h.symm⟩
  · change move a w = v at h
    subst v
    exact ⟨(a,false),Prod.ext rfl (move_invol a w)⟩

def digits (hq : 0 < q) (v : V n) (f : ↥(incident n v) → Fin q) (s : Slot) : Fin q :=
  if he : slotArc v s ∈ incident n v then f ⟨slotArc v s,he⟩ else ⟨0,hq⟩

def tagged (n : ℕ) (hq : 0 < q) : Port (incident n) (Fin q) ↪ V n × (Slot → Fin q) where
  toFun p := (p.1,digits hq p.1 p.2)
  inj' := by
    rintro ⟨v,f⟩ ⟨w,g⟩ h
    obtain ⟨rfl,hfg⟩ := Prod.mk.inj h
    congr 1
    funext e
    rcases e with ⟨e,he⟩
    obtain ⟨s,rfl⟩ := slot_complete v e he
    simpa only [digits, dif_pos he] using congrFun hfg s

def slotIndex : Slot ≃ Fin 16 :=
  let bit := finTwoEquiv.symm
  let pair := (Equiv.prodCongr bit bit).trans finProdFinEquiv
  let act := (Equiv.prodCongr bit pair).trans finProdFinEquiv
  (Equiv.prodCongr act bit).trans finProdFinEquiv

def vertexIndex (n : ℕ) : V n ≃ Fin (4^n) :=
  let word : W n ≃ Fin (2^n) := finFunctionFinEquiv
  ((Equiv.prodCongr word word).trans finProdFinEquiv).trans
    (finCongr (by rw [← mul_pow]; rfl))

def number (n q : ℕ) : V n × (Slot → Fin q) ≃ Fin (4^n * q^16) :=
  let word := (slotIndex.arrowCongr (Equiv.refl (Fin q))).trans finFunctionFinEquiv
  (Equiv.prodCongr (vertexIndex n) word).trans finProdFinEquiv

def positions (hq : 0 < q) (hL : q^16 ≤ L) :
    Port (incident (level q L)) (Fin q) ↪ Fin L := by
  have hp := pow_pos hq 16
  have h : 1 ≤ L/q^16 := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  have hs : 4^(level q L) * q^16 ≤ L :=
    (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 4 (by omega))
  exact ((tagged _ hq).trans (number _ q).toEmbedding).trans (Fin.castLEEmb hs)

/-- The predicate with a fixed input ordering at every length. -/
def language (q L : ℕ) (z : Fin L → Prop) : Prop :=
  if h : 0 < q ∧ q^16 ≤ L then
    padded (incident (level q L)) (charge (level q L)) (positions h.1 h.2) z
  else False

lemma language_mono (q L : ℕ) : Monotone (language q L) := by
  unfold language
  by_cases h : 0 < q ∧ q^16 ≤ L
  · simp only [dif_pos h]
    exact padded_monotone _ _ _
  · simp only [dif_neg h]
    exact fun _ _ _ => id

theorem exponential :
    ∃ q : ℕ, 0 < q ∧ (∀ L, Monotone (language q L)) ∧
      ∀ L : ℕ, (384 + 4*q^16) * (4*q^16) ≤ L →
        ∀ (s : ℕ) (C : MonoCircuit (Fin L) s),
          C.Computes (language q L) → 2^(L/(4*q^16)) < s := by
  obtain ⟨q,hq,hard⟩ := explicit_exponential
  refine ⟨q,hq,language_mono q,?_⟩
  intro L hL
  have h₁ := (Nat.le_mul_of_pos_left (4*q^16) (by omega : 0 < 384 + 4*q^16)).trans hL
  have h : 0 < q ∧ q^16 ≤ L := ⟨hq,by omega⟩
  unfold language
  simp only [dif_pos h]
  exact ((hard L hL).2 (positions hq h.2)).2

/-- Only one coordinate per incident arc and one target coordinate can
be nonzero, so the input vectors have uniformly bounded Hamming weight. -/
theorem row_weight (p : Port (incident n) (Fin q)) :
    (univ.filter fun i => row (incident n) (charge n) p i ≠ 0).card ≤ 17 := by
  classical
  let s := (incident n p.1).attach
  let f := fun i : ↥(incident n p.1) => some (i.val,p.2 i)
  have hs : s.card ≤ 16 := by simpa only [s,card_attach] using degree n p.1
  have sub : (univ.filter fun i => row (incident n) (charge n) p i ≠ 0) ⊆
      insert none (s.image f) := by
    intro i hi
    have hn := (mem_filter.mp hi).2
    rcases i with _|⟨e,a⟩
    · exact mem_insert_self _ _
    by_cases he : e ∈ incident n p.1
    · have ha : p.2 ⟨e,he⟩ = a := by
        by_contra ha
        simp [row,he,ha] at hn
      exact mem_insert_of_mem (mem_image.mpr ⟨⟨e,he⟩,mem_attach _ _,by subst a; rfl⟩)
    · simp [row,he] at hn
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans hs) 1))

end PCL.Walsh

