module

public import Lifting.Balanced.SOS

@[expose] public section

/-!
# Hoeffding decomposition over a finite probability space

We split each identity kernel as the mean plus the centered part, group
subsets by size and use orthogonality to compare with *any* lower-degree fit.
No full support assumption is needed for the one-letter law.
-/

noncomputable section
namespace Balanced.Swap
open Finset
namespace Hoeffding
open scoped Classical
variable {Ω I : Type} [Fintype Ω] {n : ℕ} (p : Ω → ℝ)
abbrev W (n : ℕ) (Ω : Type) := Fin n → Ω
abbrev S (n : ℕ) := Finset (Fin n)

def ker (s : S n) (i : Fin n) (x y : Ω) : ℝ :=
  if i ∈ s then (if x = y then 1 else 0) - p y else p y

def wt (s : S n) (x y : W n Ω) := ∏ i, ker p s i (x i) (y i)
def proj (s : S n) (f : W n Ω → ℝ) (x : W n Ω) := ∑ y, wt p s x y * f y

lemma depends (s : S n) (f : W n Ω → ℝ) (x y : W n Ω)
    (h : ∀ i ∈ s, x i = y i) : proj p s f x = proj p s f y := by
  refine sum_congr rfl fun z _ => congrArg (· * f z) ?_
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s
  · rw [h i hi]
  simp [ker,hi]

def sync (s : S n) (i : Fin n) (x y : Ω) : ℝ :=
  if i ∈ s then (if x = y then 1 else 0) else p y

lemma sync_eval (hp : ∑ x, p x = 1) (s : S n) (g : W n Ω → ℝ)
    (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y) (x : W n Ω) :
    g x = ∑ y, (∏ i, sync p s i (x i) (y i)) * g y := by
  have hu : (∑ y : W n Ω, ∏ i, sync p s i (x i) (y i)) = 1 := by
    rw [← Fintype.prod_sum (fun i => sync p s i (x i))]
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ s <;> simp [sync,hi,hp]
  calc
    _ = (∑ y : W n Ω, ∏ i, sync p s i (x i) (y i)) * g x := by rw [hu,one_mul]
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : ∀ i ∈ s, x i = y i
      · rw [hg x y h]
      push Not at h
      obtain ⟨i,hi,hxy⟩ := h
      rw [prod_eq_zero (mem_univ i) (by simp [sync,hi,hxy]), zero_mul,zero_mul]

def μ (x : W n Ω) := ∏ i, p (x i)
def dot (f g : W n Ω → ℝ) := ∑ x, μ p x * (f x * g x)

lemma orth (hp : ∑ x, p x = 1) {s t : S n} (hst : ¬s ⊆ t) (f g : W n Ω → ℝ)
    (hg : ∀ x y, (∀ i ∈ t, x i = y i) → g x = g y) :
    dot p (proj p s f) g = 0 := by
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hst
  have he (y z : W n Ω) :
      (∑ x, μ p x * wt p s x y * ∏ i, sync p t i (x i) (z i)) = 0 := by
    simp only [μ, wt, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => p a * ker p s i a (y i) * sync p t i a (z i))]
    apply prod_eq_zero (mem_univ j)
    simp [ker,sync,hj,hj',mul_sub, sum_sub_distrib,← sum_mul, hp]
  unfold dot proj
  conv_lhs => arg 2; ext x; arg 2; arg 2; rw [sync_eval p hp t g hg x]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun z _ => ?_
  convert congrArg (· * (f z * g y)) (he z y) using 1
  · rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    ring
  · rw [zero_mul]


def mix (t : ℝ) (x y : Ω) : ℝ :=
  t * ((if x = y then 1 else 0) - p y) + p y

def level (k : ℕ) (f : W n Ω → ℝ) (x : W n Ω) : ℝ :=
  ∑ s : S n with s.card = k, proj p s f x

omit [Fintype Ω] in
lemma mixed_prod (t : ℝ) (x y : W n Ω) :
    (∑ s : S n, t^s.card * wt p s x y) = ∏ i, mix p t (x i) (y i) := by
  unfold mix
  rw [prod_add, powerset_univ]
  refine sum_congr rfl fun s _ => ?_
  unfold wt ker
  rw [prod_ite, prod_mul_distrib, prod_const]
  have ha : univ.filter (fun i => i ∈ s) = s := by ext; simp
  have hb : univ.filter (fun i => i ∉ s) = univ \ s := by ext; simp
  rw [ha,hb,mul_assoc]

lemma generating (f : W n Ω → ℝ) (t : ℝ) (x : W n Ω) :
    (∑ k ∈ range (n+1), t^k * level p k f x) =
      ∑ y, (∏ i, mix p t (x i) (y i)) * f y := by
  have hmap (s : S n) (_ : s ∈ univ) : s.card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ s))
  calc
    _ = ∑ k ∈ range (n+1), ∑ s : S n with s.card = k, t^s.card * proj p s f x := by
      refine sum_congr rfl fun k _ => ?_
      rw [level,mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [(mem_filter.mp hs).2]
    _ = ∑ s : S n, t^s.card * proj p s f x := sum_fiberwise_of_maps_to hmap _
    _ = _ := by
      simp only [proj, ← mixed_prod, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]

lemma reconstruction (hp : ∑ i, p i = 1) (f : W n Ω → ℝ) (x : W n Ω) :
    (∑ k ∈ range (n+1), level p k f x) = f x := by
  have h := sync_eval p hp univ f (fun _ _ e => congrArg f (funext fun i => e i (mem_univ i))) x
  simpa [mix, sync] using (generating p f 1 x).trans (by simpa [mix, sync] using h.symm)

lemma level_degree (k : ℕ) (f : W n Ω → ℝ) :
    DegreeLT (k+1) (level p k f) := by
  unfold level
  generalize hs : univ.filter (fun s : S n => s.card = k) = S₀
  have h : ∀ s ∈ S₀, (s : S n).card = k := by
    intro s h
    rw [← hs] at h
    exact (mem_filter.mp h).2
  clear hs
  induction S₀ using Finset.induction_on with
  | empty => simpa using (DegreeLT.zero (α := Ω) (i := Fin n) (d := k+1))
  | @insert s S₀ hn ih =>
    simp only [sum_insert hn]
    exact .add (.depends s (by rw [h s (mem_insert_self _ _)]; omega) _ (depends p s f))
      (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma dot_sym (f g : W n Ω → ℝ) : dot p f g = dot p g f := by
  exact sum_congr rfl fun _ _ => by rw [mul_comm (f _)]

lemma dot_sum {α : Type} (s : Finset α) (f : W n Ω → ℝ) (g : α → W n Ω → ℝ) :
    dot p f (fun x => ∑ j ∈ s, g j x) = ∑ j ∈ s, dot p f (g j) := by
  simp only [dot, mul_sum]
  rw [sum_comm]

lemma level_orth (hp : ∑ x, p x = 1) {k : ℕ} (f g : W n Ω → ℝ)
    (hg : DegreeLT k g) : dot p (level p k f) g = 0 := by
  induction hg with
  | zero => simp [dot]
  | depends t ht g hg =>
    rw [dot_sym]
    unfold level
    rw [dot_sum p _ _ (fun s => proj p s f)]
    refine sum_eq_zero fun s hs => ?_
    rw [dot_sym]
    apply orth p hp _ f g hg
    intro h
    have he := card_le_card h
    rw [(mem_filter.mp hs).2] at he
    omega
  | add _ _ ha hb =>
    simp only [dot, mul_add, sum_add_distrib] at ha hb ⊢
    rw [ha,hb,zero_add]
  | smul a _ h =>
    simp only [dot, mul_left_comm _ a, ← mul_sum] at h ⊢
    rw [h,mul_zero]

lemma same_degree (hp : ∑ x, p x = 1) (f : W n Ω → ℝ) {k : ℕ} (hk : k < n+1) :
    dot p (level p k f) f = dot p (level p k f) (level p k f) := by
  have low {i j : ℕ} (h : j < i) : dot p (level p i f) (level p j f) = 0 := by
    rw [dot_sym]
    unfold level
    rw [dot_sum p _ _ (fun s => proj p s f)]
    refine sum_eq_zero fun s hs => ?_
    rw [dot_sym, dot_sum p _ _ (fun t => proj p t f)]
    refine sum_eq_zero fun t ht => ?_
    apply orth p hp _ f _ (depends p t f)
    intro hh
    have he := card_le_card hh
    rw [(mem_filter.mp hs).2, (mem_filter.mp ht).2] at he
    omega
  calc
    _ = dot p (level p k f) (fun x => ∑ j ∈ range (n+1), level p j f x) := by
      simp_rw [reconstruction p hp]
    _ = _ := by
      rw [dot_sum p _ _ (fun j => level p j f), sum_eq_single_of_mem k (mem_range.mpr hk)]
      intro j _ hj
      rcases lt_or_gt_of_ne hj with h|h
      · exact low h
      · rw [dot_sym]
        exact low h

lemma best (h0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (f g : W n Ω → ℝ) {k : ℕ} (hk : k < n+1) (hg : DegreeLT k g) :
    (∑ x, μ p x * (level p k f x)^2) ≤ ∑ x, μ p x * (f x - g x)^2 := by
  have horth := level_orth p hp f g hg
  have he := same_degree p hp f hk
  have h : 0 ≤ ∑ x, μ p x * ((f x - g x) - level p k f x)^2 :=
    sum_nonneg fun i _ => mul_nonneg (prod_nonneg fun _ _ => h0 _) (sq_nonneg _)
  have ident (x : W n Ω) :
      μ p x * ((f x - g x) - level p k f x)^2 =
      μ p x * (f x - g x)^2 + μ p x * (level p k f x)^2 -
        2 * (μ p x * (level p k f x * f x)) + 2 * (μ p x * (level p k f x * g x)) := by ring
  simp only [ident, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  simp only [dot, ← sq] at horth he
  linarith

lemma sq_avg {α : Type} [Fintype α] (w f : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) :
    (∑ i, w i * f i)^2 ≤ ∑ i, w i * (f i)^2 := by
  let a := ∑ i, w i * f i
  have h : (∑ i, (2 * a * (w i * f i) - w i * a^2)) ≤ ∑ i, w i * (f i)^2 :=
    sum_le_sum fun i _ => by nlinarith only [mul_nonneg (hw i) (sq_nonneg (f i - a))]
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hm] at h
  change 2*a*a - 1*a^2 ≤ _ at h
  change a^2 ≤ _
  linarith

lemma smooth_bound [Fintype I] (h0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (F : W n Ω → I → ℝ) (hF : ∀ x, ∑ i, (F x i)^2 ≤ 1)
    (x : W n Ω) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ i, (∑ k ∈ range (n+1), t^k * level p k (fun w => F w i) x)^2) ≤ 1 := by
  let w (y : W n Ω) := ∏ i, mix p t (x i) (y i)
  have hw (y : W n Ω) : 0 ≤ w y := by
    apply prod_nonneg
    intro i _
    unfold mix
    split <;> nlinarith [mul_nonneg (sub_nonneg.mpr ht') (h0 (y i))]
  have hm : ∑ y, w y = 1 := by
    unfold w
    rw [← Fintype.prod_sum (fun i => mix p t (x i))]
    apply prod_eq_one
    intro i _
    simp [mix,sum_add_distrib, ← mul_sum,sum_sub_distrib,hp]
  simp_rw [generating]
  refine le_trans (sum_le_sum fun i _ => sq_avg w (fun y => F y i) hw hm) ?_
  rw [sum_comm]
  refine le_trans ?_ hm.le
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (hw y) (hF y)

end Hoeffding

open Hoeffding

/-- Orthogonal homogeneous components with a pointwise contraction for
every noise level, and a best-approximation bound at every degree. -/
theorem hoeffding {Ω I : Type} [Fintype Ω] [Fintype I] {n : ℕ}
    (law : Ω → ℝ) (h0 : ∀ x, 0 ≤ law x) (h1 : (∑ x, law x) = 1)
    (F : (Fin n → Ω) → I → ℝ) (hF : ∀ w, ∑ i, (F w i)^2 ≤ 1) :
    ∃ U : ℕ → (Fin n → Ω) → I → ℝ,
      (∀ k < n+1, ∀ i, DegreeLT (k+1) (fun w => U k w i)) ∧
      (∀ w i, ∑ k ∈ range (n+1), U k w i = F w i) ∧
      (∀ w (t : ℝ), 0 ≤ t → t ≤ 1 → ∑ i, (∑ k ∈ range (n+1), t^k * U k w i)^2 ≤ 1) ∧
      (∀ k < n+1, ∀ P : (Fin n → Ω) → I → ℝ, (∀ i, DegreeLT k (fun w => P w i)) →
        (∑ w, (∏ j, law (w j)) * ∑ i, (U k w i)^2) ≤
          (∑ w, (∏ j, law (w j)) * ∑ i, (F w i - P w i)^2)) := by
  refine ⟨fun k w i => level law k (fun x => F x i) w,
    fun k _ i => level_degree law k (fun x => F x i),
    fun w i => reconstruction law h1 (fun x => F x i) w,
    fun w _ ht ht' => smooth_bound law h0 h1 F hF w ht ht', ?_⟩
  intro k hk P hP
  simp only [mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun i _ => best law h0 h1 (fun w => F w i) (fun w => P w i) hk (hP i)

end Balanced.Swap
