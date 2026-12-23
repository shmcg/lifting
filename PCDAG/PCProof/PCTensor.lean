import PCProof.PCChannel
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensorization of finite-channel entropy contraction

Split off a coordinate. Conditional on its output, the law on the remaining
input is a mixture of the original rows. Log-sum controls its conditional
divergence. Working with unnormalized rows avoids conditioning on null events.
-/
namespace PCAll.Channel
open Finset Real Removal
noncomputable section
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {K : X → Y → ℝ} {p r : X → ℝ}

private theorem pos_entry {s : X → ℝ} (h : 0 < ∑ i, s i) : ∃ i, 0 < s i := by
  by_contra! he
  exact h.not_ge (sum_nonpos fun i _ => he i)

theorem push_total (h : ∀ x, Law (K x)) (r : X → ℝ) :
    ∑ y, push K r y = ∑ x, r x := by
  unfold push
  rw [sum_comm]
  simp_rw [← mul_sum, fun x => (h x).total, mul_one]

theorem push_nn (h : ∀ x, Law (K x)) (hr : ∀ x, 0 ≤ r x) (y : Y) :
    0 ≤ push K r y := sum_nonneg fun x _ => mul_nonneg (hr x) ((h x).nn y)

theorem push_supported (h : ∀ x, Law (K x)) (hr : ∀ x, 0 ≤ r x)
    (hp : ∀ x, 0 ≤ p x) (hs : ∀ x, 0 < r x → 0 < p x) (y : Y) :
    0 < push K r y → 0 < push K p y := by
  intro hy
  obtain ⟨x,hx⟩ := pos_entry hy
  have hK := (h x).nn y
  have h₁ : 0 < r x := (hr x).lt_of_ne (fun e => by simp [← e] at hx)
  have h₂ : 0 < K x y := hK.lt_of_ne (fun e => by simp [← e] at hx)
  exact (mul_pos (hs x h₁) h₂).trans_le (single_le_sum (f := fun i => p i * K i y)
    (fun i _ => mul_nonneg (hp i) ((h i).nn y)) (mem_univ x))

private theorem term_scaled (a u v : ℝ) : term (a*u) (a*v) = a * term u v := by
  by_cases ha : a = 0
  · simp [term,ha]
  rw [term,term,mul_div_mul_left _ _ ha,mul_assoc]

private theorem kl_scaled (a : ℝ) (r p : X → ℝ) :
    kl (fun x => a*r x) (fun x => a*p x) = a * kl r p := by
  simp only [kl, term_scaled, mul_sum]

omit [Fintype Y] in
private theorem push_scaled (a : ℝ) (r : X → ℝ) (K : X → Y → ℝ) :
    push K (fun x => a*r x) = fun y => a * push K r y := by
  funext y
  simp only [push, mul_assoc, mul_sum]

private theorem Contract.row (h : Contract p K) (r : X → ℝ)
    (hn : ∀ x, 0 ≤ r x) (hs : ∀ x, 0 < r x → 0 < p x) :
    let m := ∑ x, r x
    4 * kl (push K r) (fun y => m * push K p y) ≤ kl r (fun x => m * p x) := by
  intro m
  have hm : 0 ≤ m := sum_nonneg fun x _ => hn x
  rcases hm.eq_or_lt with he | he
  · have hz (x : X) : r x = 0 :=
      le_antisymm ((single_le_sum (f := r) (fun i _ => hn i) (mem_univ x)).trans he.ge) (hn x)
    simp [kl,push,term,hz]
  let u := fun x => r x / m
  have hu : Law u := ⟨fun x => div_nonneg (hn x) he.le, by
    unfold u
    rw [← sum_div, div_self he.ne']⟩
  have hs' : ∀ x, 0 < u x → 0 < p x := by
    intro x hx
    apply hs
    exact (hn x).lt_of_ne (fun e => by simp [u,← e] at hx)
  have hr : r = fun x => m * u x := by
    funext x
    exact (mul_div_cancel₀ _ he.ne').symm
  change 4 * kl (push K r) (fun y => m * push K p y) ≤ kl r (fun x => m * p x)
  rw [hr,push_scaled,kl_scaled,kl_scaled,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.bound u hu hs') he.le

/-- Chain rule for one row. The reference row has total scale b. -/
private theorem chain_row (r p : X → ℝ) (b : ℝ) (hn : ∀ x, 0 ≤ r x)
    (hs : ∀ x, 0 < r x → 0 < b ∧ 0 < p x) :
    kl r (fun x => b * p x) =
    term (∑ x, r x) b + kl r (fun x => (∑ i, r i) * p x) := by
  let m := ∑ x, r x
  unfold kl
  conv_rhs => lhs; unfold term
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases (hn x).eq_or_lt with e|e
  · simp only [term,← e,zero_mul,add_zero]
  have hm : 0 < m := e.trans_le (single_le_sum (f := r) (fun i _ => hn i) (mem_univ x))
  obtain ⟨hb,hp⟩ := hs x e
  change term (r x) (b * p x) = r x * log (m / b) + term (r x) (m * p x)
  rw [term,term,log_div e.ne' (by positivity),log_div hm.ne' hb.ne',
    log_div e.ne' (by positivity),log_mul hb.ne' hp.ne',log_mul hm.ne' hp.ne']
  ring

theorem Contract.subprob (h : Contract p K) (r : X → ℝ)
    (hn : ∀ x, 0 ≤ r x) (hm : ∑ x, r x ≤ 1) (hs : ∀ x, 0 < r x → 0 < p x) :
    4 * kl (push K r) (push K p) ≤ kl r p := by
  have hin := chain_row r p 1 hn (fun x hx => ⟨one_pos,hs x hx⟩)
  have hout := chain_row (push K r) (push K p) 1 (push_nn h.kernel hn)
    (fun y hy => ⟨one_pos,push_supported h.kernel hn h.ref.nn hs y hy⟩)
  simp only [one_mul, push_total h.kernel r] at hin hout
  have h0 : 0 ≤ ∑ x, r x := sum_nonneg (fun x _ => hn x)
  have hle : term (∑ x, r x) 1 ≤ 0 := by
    rw [term,div_one]
    exact mul_nonpos_of_nonneg_of_nonpos h0 (log_nonpos h0 hm)
  have hh := h.row r hn hs
  dsimp only at hh
  linarith only [hin,hout,hle,hh]

private def pairKL (u : X → A → ℝ) (p : X → ℝ) (q : A → ℝ) :=
  ∑ x, kl (u x) (fun a => p x * q a)

private theorem pair_chain (u : X → A → ℝ) (p : X → ℝ) (q : A → ℝ)
    (hn : ∀ x a, 0 ≤ u x a) (hs : ∀ x a, 0 < u x a → 0 < p x ∧ 0 < q a) :
    pairKL u p q = kl (fun x => ∑ a, u x a) p +
      ∑ x, kl (u x) (fun a => (∑ b, u x b) * q a) := by
  unfold pairKL
  simp_rw [fun x => chain_row (u x) q (p x) (hn x) (hs x), sum_add_distrib]
  rfl

private def mix (K : X → Y → ℝ) (u : X → A → ℝ) (y : Y) (a : A) :=
  ∑ x, K x y * u x a

omit [Fintype Y] in
private theorem mix_sum (K : X → Y → ℝ) (u : X → A → ℝ) (y : Y) :
    ∑ a, mix K u y a = push K (fun x => ∑ a, u x a) y := by
  unfold mix push
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype A] in
private theorem mix_nn (h : ∀ x, Law (K x)) {u : X → A → ℝ} (hn : ∀ x a, 0 ≤ u x a)
    (y : Y) (a : A) : 0 ≤ mix K u y a :=
  sum_nonneg fun x _ => mul_nonneg ((h x).nn y) (hn x a)

omit [Fintype A] in
private theorem mix_support (h : Contract p K) {u : X → A → ℝ} {q : A → ℝ}
    (hn : ∀ x a, 0 ≤ u x a) (hs : ∀ x a, 0 < u x a → 0 < p x ∧ 0 < q a)
    (y : Y) (a : A) (hpos : 0 < mix K u y a) : 0 < push K p y ∧ 0 < q a := by
  obtain ⟨x,hx⟩ := pos_entry hpos
  have hk := ((h.kernel x).nn y).lt_of_ne (fun e => by simp [← e] at hx)
  have hu := (hn x a).lt_of_ne (fun e => by simp [← e] at hx)
  refine ⟨?_,(hs x a hu).2⟩
  exact (mul_pos (hs x a hu).1 hk).trans_le (single_le_sum (f := fun x => p x * K x y)
    (fun i _ => mul_nonneg (h.ref.nn i) ((h.kernel i).nn y)) (mem_univ x))

/-- Conditioning on a randomized function of the first coordinate can
only decrease the average conditional divergence of the second coordinate. -/
private theorem mix_kl (h : ∀ x, Law (K x)) (u : X → A → ℝ) (q : A → ℝ)
    (hq : Law q) (hn : ∀ x a, 0 ≤ u x a) (hs : ∀ x a, 0 < u x a → 0 < q a) :
    (∑ y, kl (mix K u y) (fun a => (∑ b, mix K u y b) * q a)) ≤
      ∑ x, kl (u x) (fun a => (∑ b, u x b) * q a) := by
  let m := fun x => ∑ b, u x b
  have h0 (x : X) : 0 ≤ m x := sum_nonneg (fun a _ => hn x a)
  have he (y : Y) (a : A) :
      term (mix K u y a) ((∑ b, mix K u y b) * q a) ≤
        ∑ x, K x y * term (u x a) (m x * q a) := by
    simp_rw [← term_scaled]
    apply log_sum (fun x => K x y * u x a) (fun x => K x y * (m x * q a))
      (fun x => mul_nonneg ((h x).nn y) (hn x a))
      (fun x => mul_nonneg ((h x).nn y) (mul_nonneg (h0 x) (hq.nn a)))
    · intro x hx
      have hk := ((h x).nn y).lt_of_ne (fun e => by simp [← e] at hx)
      have hu := (hn x a).lt_of_ne (fun e => by simp [← e] at hx)
      have hm := hu.trans_le (single_le_sum (f := u x) (fun b _ => hn x b) (mem_univ a))
      exact mul_pos hk (mul_pos hm (hs x a hu))
    · rw [mix_sum, push, sum_mul]
      apply le_of_eq
      exact sum_congr rfl fun x _ => by unfold m; ring
  calc
    _ ≤ ∑ y, ∑ x, K x y * kl (u x) (fun a => m x * q a) := by
      apply sum_le_sum
      intro y _
      unfold kl
      simp_rw [mul_sum]
      rw [sum_comm (s := (univ : Finset X))]
      exact sum_le_sum fun a _ => he y a
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul, fun x => (h x).total, one_mul]
      rfl

variable {q : A → ℝ} {L : A → B → ℝ}

private theorem pair_bound (h : Contract p K) (g : Contract q L) (u : X → A → ℝ)
    (hn : ∀ x a, 0 ≤ u x a) (ht : ∑ x, ∑ a, u x a = 1)
    (hs : ∀ x a, 0 < u x a → 0 < p x ∧ 0 < q a) :
    4 * pairKL (fun y => push L (mix K u y)) (push K p) (push L q) ≤ pairKL u p q := by
  let m := fun x => ∑ a, u x a
  have hm : Law m := ⟨fun x => sum_nonneg fun a _ => hn x a, ht⟩
  have hms (x : X) (hx : 0 < m x) : 0 < p x := by
    obtain ⟨a, ha⟩ := pos_entry hx
    exact (hs x a ha).1
  have hmn := mix_nn h.kernel hn
  have hsu := mix_support h hn hs
  have hn' (y : Y) := push_nn g.kernel (hmn y)
  have hs' (y : Y) (b : B) (hb : 0 < push L (mix K u y) b) :
      0 < push K p y ∧ 0 < push L q b := by
    refine ⟨?_, push_supported g.kernel (hmn y) g.ref.nn (fun a ha => (hsu y a ha).2) b hb⟩
    obtain ⟨a, ha⟩ := pos_entry hb
    exact (hsu y a ((hmn y a).lt_of_ne (fun e => by simp [← e] at ha))).1
  rw [pair_chain _ _ _ hn' hs', pair_chain u p q hn hs, mul_add]
  simp_rw [fun y => push_total g.kernel (mix K u y)]
  refine add_le_add ?_ ?_
  · simp_rw [mix_sum]
    exact h.bound m hm hms
  · rw [mul_sum]
    apply le_trans _ (mix_kl h.kernel u q g.ref hn (fun x a ha => (hs x a ha).2))
    exact sum_le_sum fun y _ => g.row _ (hmn y) (fun a ha => (hsu y a ha).2)

private theorem product_law (hp : Law p) (hq : Law q) :
    Law (fun z : X × A => p z.1 * q z.2) := by
  refine ⟨fun z => mul_nonneg (hp.nn _) (hq.nn _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, hq.total, mul_one, hp.total]

private theorem pair_eq (r : X × A → ℝ) (p : X → ℝ) (q : A → ℝ) :
    kl r (fun z => p z.1 * q z.2) = pairKL (fun x a => r (x,a)) p q := by
  rw [kl, Fintype.sum_prod_type]
  rfl

private def parallel (K : X → Y → ℝ) (L : A → B → ℝ) (z : X × A) (w : Y × B) :=
  K z.1 w.1 * L z.2 w.2

omit [Fintype Y] [Fintype B] in
private theorem push_parallel (K : X → Y → ℝ) (L : A → B → ℝ) (r : X × A → ℝ)
    (y : Y) (b : B) :
    push (parallel K L) r (y,b) = push L (mix K (fun x a => r (x,a)) y) b := by
  rw [push,Fintype.sum_prod_type,push,sum_comm]
  apply sum_congr rfl
  intro a _
  rw [mix,sum_mul]
  exact sum_congr rfl fun x _ => by unfold parallel; dsimp; ring

omit [Fintype Y] [Fintype B] in
private theorem push_product (K : X → Y → ℝ) (L : A → B → ℝ) (p : X → ℝ) (q : A → ℝ) :
    push (parallel K L) (fun z => p z.1 * q z.2) =
      fun w => push K p w.1 * push L q w.2 := by
  funext w
  rw [push,Fintype.sum_prod_type,push,push,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl fun a _ => by unfold parallel; dsimp; ring

theorem Contract.prod (h : Contract p K) (g : Contract q L) :
    Contract (fun z : X × A => p z.1 * q z.2)
      (fun z (w : Y × B) => K z.1 w.1 * L z.2 w.2) := by
  refine ⟨product_law h.ref g.ref,fun z => product_law (h.kernel z.1) (g.kernel z.2),?_⟩
  intro r hr hs
  have ht := hr.total
  rw [Fintype.sum_prod_type] at ht
  have hsup (x : X) (a : A) (ha : 0 < r (x,a)) : 0 < p x ∧ 0 < q a := by
    have hh : 0 < p x * q a := hs (x,a) ha
    exact ⟨(h.ref.nn x).lt_of_ne (fun e => by simp [← e] at hh),
      (g.ref.nn a).lt_of_ne (fun e => by simp [← e] at hh)⟩
  change 4 * kl (push (parallel K L) r)
    (push (parallel K L) (fun z => p z.1 * q z.2)) ≤ _
  rw [push_product, pair_eq, pair_eq]
  simp_rw [push_parallel]
  exact pair_bound h g (fun x a => r (x,a)) (fun _ _ => hr.nn _) ht hsup

private theorem reindex_law (e : A ≃ X) (h : Law p) : Law (fun a => p (e a)) :=
  ⟨fun a => h.nn (e a),(e.sum_comp p).trans h.total⟩

private theorem reindex_kl (e : A ≃ X) (r p : X → ℝ) :
    kl (fun a => r (e a)) (fun a => p (e a)) = kl r p :=
  e.sum_comp (fun x => term (r x) (p x))

omit [Fintype Y] [Fintype B] in
private theorem reindex_push (e : A ≃ X) (f : B ≃ Y) (r : A → ℝ) (K : X → Y → ℝ) :
    push (fun a b => K (e a) (f b)) r = fun b => push K (fun x => r (e.symm x)) (f b) := by
  funext b
  exact Fintype.sum_equiv e _ _ (fun a => by simp)

theorem Contract.reindex (h : Contract p K) (e : A ≃ X) (f : B ≃ Y) :
    Contract (fun a => p (e a)) (fun a b => K (e a) (f b)) := by
  refine ⟨reindex_law e h.ref, fun a => reindex_law f (h.kernel (e a)),?_⟩
  intro u hu hs
  have hh := h.bound (fun x => u (e.symm x)) (reindex_law e.symm hu)
    (fun x hx => by simpa using hs (e.symm x) hx)
  rw [reindex_push, reindex_push, reindex_kl]
  simp only [e.apply_symm_apply]
  apply hh.trans
  exact le_of_eq (Fintype.sum_equiv e.symm _ _ (fun x => by simp))

private theorem singleton [Unique X] [Unique Y] :
    Contract (fun _ : X => 1) (fun _ (_ : Y) => 1) := by
  refine ⟨⟨fun _ => zero_le_one,by simp⟩,fun _ => ⟨fun _ => zero_le_one, by simp⟩,?_⟩
  intro r hr _
  have h := hr.total
  rw [Fintype.sum_unique] at h
  simp [push,kl,term,h]

/-- Tensorization permits a different reference law and a different channel
at each coordinate, and the input may correlate all coordinates. -/
theorem tensor {V : Type} [Fintype V] [DecidableEq V] (q : V → X → ℝ) (K : V → X → Y → ℝ)
    (hc : ∀ i, Contract (q i) (K i)) :
    Contract (fun x : V → X => ∏ i, q i (x i))
      (fun x (y : V → Y) => ∏ i, K i (x i) (y i)) := by
  classical
  refine Fintype.induction_empty_option
    (P := fun V => ∀ [DecidableEq V] (q : V → X → ℝ) (K : V → X → Y → ℝ),
      (∀ i, Contract (q i) (K i)) →
        Contract (fun x : V → X => ∏ i, q i (x i))
          (fun x (y : V → Y) => ∏ i, K i (x i) (y i))) ?_ ?_ ?_ V q K hc
  · intro V U _ e ih _ q K hc
    letI := Fintype.ofEquiv U e.symm
    have h := ih (fun i => q (e i)) (fun i => K (e i)) (fun i => hc (e i))
    let ex := e.symm.arrowCongr (Equiv.refl X)
    let ey := e.symm.arrowCongr (Equiv.refl Y)
    have hq : (fun x : U → X => ∏ i, q i (x i)) =
        (fun x => ∏ i, q (e i) (ex x i)) := by
      funext x
      exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    have hK : (fun x : U → X => fun y : U → Y => ∏ i, K i (x i) (y i)) =
        (fun x y => ∏ i, K (e i) (ex x i) (ey y i)) := by
      funext x y
      exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
    rw [hq,hK]
    exact h.reindex ex ey
  · intro _ q K hc
    simp only [Fintype.prod_empty]
    exact singleton
  · intro V _ ih _ q K hc
    have h := (hc none).prod (ih (fun i => q (some i)) (fun i => K (some i))
      (fun i => hc (some i)))
    simp only [Fintype.prod_option]
    exact h.reindex (Equiv.piOptionEquivProd (β := fun _ => X))
      (Equiv.piOptionEquivProd (β := fun _ => Y))

end
end PCAll.Channel
