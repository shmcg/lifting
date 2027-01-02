import Lifting.Revision.HCOne

/-! The mixed signed estimate in the proof of Theorem 5.7.
We split each letter into a constant and a centered component. The two
color laws have proportional centered kernels. Using the less frequent
color keeps the multiplier for the other color bounded by one. -/
noncomputable section
namespace BaseLimit
open Finset Arbitrary Arbitrary.Nec Balanced.Positive UnitCost
open Balanced (Word sgn weightedMass)
open scoped BigOperators

namespace Mixed
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  {G : Gadget X Y} {l p : ℝ} {n : ℕ}

lemma mass_scale (l c : ℝ) (f : Word n → ℝ) :
    weightedMass l (fun z => c * f z) = |c| * weightedMass l f := by
  simp only [weightedMass,Balanced.fourier,mul_assoc,← mul_expect,abs_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- An active letter may use any two multipliers bounded by 1/l. -/
lemma mass_pre (hl : 1 < l) (c : Bool → ℝ) (hc : ∀ b, |c b| ≤ 1/l) (f : Word n → ℝ) :
    weightedMass l (fun z : Word (n+1) => c (z 0) * f (Fin.tail z)) ≤ weightedMass l f := by
  let a := (c false + c true)/2
  let b := (c false - c true)/2
  have he (s : Bool) (z : Word n) :
      c s * f z = a * f z + sgn s * (b * f z) := by
    cases s <;> simp [a,b,sgn] <;> ring
  rw [Arbitrary.Positive.mass_split l _ (fun z => a*f z) (fun z => b*f z) (by
    intro t z; simp only [Fin.cons_zero,Fin.tail_cons]; exact he t z),
    mass_scale,mass_scale,← mul_assoc,← add_mul]
  have hl' := zero_lt_one.trans hl
  have hb : |a|+|b| ≤ 1/l := by
    have h₀ := abs_le.mp (hc false)
    have h₁ := abs_le.mp (hc true)
    unfold a b
    rw [abs_eq_max_neg,abs_eq_max_neg]
    rcases le_total ((c false+c true)/2) (-((c false+c true)/2)) with h|h <;>
      rcases le_total ((c false-c true)/2) (-((c false-c true)/2)) with h'|h' <;>
        simp only [max_eq_left h, max_eq_right h, max_eq_left h', max_eq_right h'] <;> linarith
  refine mul_le_of_le_one_left (sum_nonneg fun s _ => mul_nonneg (pow_nonneg hl'.le _) (abs_nonneg _)) ?_
  nlinarith [((le_div_iff₀ hl').mp hb), abs_nonneg a]

def weight (Y : Type) [Fintype Y] : Option Y → ℝ
  | none => 1
  | some y => unif Y y

lemma weight_nn (i : Option Y) : 0 ≤ weight Y i := by
  cases i <;> simp [weight,unif]

lemma wsum (f : Option Y → ℝ) :
    ∑ i, weight Y i * f i = f none + 𝔼 y, f (some y) := by
  rw [Fintype.sum_option]
  simp only [weight,one_mul,← avg_unif]
  rfl

def row (G : Gadget X Y) (s : Bool) (l : ℝ) (u : X → ℝ) : Option Y → ℝ
  | none => 𝔼 x, u x
  | some y => l * 𝔼 x, u x * (G.dens s x y - 1)

def col (v : Y → ℝ) : Option Y → ℝ
  | none => 𝔼 y, v y
  | some y => v y - 𝔼 z, v z

lemma col_energy [Nonempty Y] (v : Y → ℝ) :
    ∑ i, weight Y i * (col v i)^2 = 𝔼 y, v y ^ 2 := by
  rw [wsum]
  simp only [col,sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,
    ← mul_expect,Fintype.expect_const]
  ring

variable [Nonempty X] [Nonempty Y]

lemma minority (G : Gadget X Y) :
    ∃ (s : Bool) (c : Bool → ℝ), (∀ b, |c b| ≤ 1) ∧
      ∀ b x y, G.dens b x y = 1 + c b * (G.dens s x y - 1) := by
  obtain ⟨s,hs⟩ : ∃ s, G.freq s ≤ G.freq (!s) := by
    rcases le_total (G.freq false) (G.freq true) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hp := G.freq_pos s
  have hn := G.freq_pos (!s)
  refine ⟨s,fun b => if b = s then 1 else -(G.freq s/G.freq (!s)), ?_, ?_⟩
  · intro b
    dsimp only
    split
    · simp
    · rw [abs_neg,abs_of_pos (div_pos hp hn)]
      exact (div_le_one hn).mpr hs
  intro b x y
  dsimp only
  split
  · next he => subst b; ring
  · next he =>
    have hy : b = !s := by cases b <;> cases s <;> simp_all
    subst b
    have h := freq_sum G s
    have he' : G.edge s x y + G.edge (!s) x y = 1 := by
      cases s <;> cases h' : G.g x y <;> norm_num [Gadget.edge,h']
    unfold Gadget.dens
    field_simp
    linarith

lemma centered [Regular G] (s : Bool) (u : X → ℝ) :
    (𝔼 y, 𝔼 x, u x * (G.dens s x y - 1)) = 0 := by
  rw [expect_comm]
  simp only [← mul_expect,expect_sub_distrib,G.row,Fintype.expect_const,sub_self,mul_zero]

lemma letter [Regular G] {s b : Bool} {c : ℝ}
    (h : ∀ x y, G.dens b x y = 1 + c * (G.dens s x y - 1))
    (hl : 0 < l) (u : X → ℝ) (v : Y → ℝ) :
    (𝔼 x, 𝔼 y, u x * v y * G.dens b x y) =
    ∑ i, weight Y i * ((if i = none then 1 else c/l) * (row G s l u i * col v i)) := by
  classical
  rw [wsum]
  simp only [row,col,ite_true,Option.some_ne_none,ite_false,one_mul]
  have he (y) : (𝔼 x, u x * v y * G.dens b x y) =
      (𝔼 x, u x) * v y + c * ((𝔼 x, u x * (G.dens s x y - 1)) * v y) := by
    simp only [h,expect_mul,mul_expect,← expect_add_distrib]
    exact expect_congr rfl fun x _ => by ring
  rw [expect_comm]
  simp_rw [he]
  have h' (y : Y) : (l * (𝔼 x, u x * (G.dens s x y - 1))) * (v y - 𝔼 i, v i) =
      l * (((𝔼 x, u x * (G.dens s x y - 1)) * v y) -
        (𝔼 x, u x * (G.dens s x y - 1)) * (𝔼 i, v i)) := by ring
  simp only [h',expect_add_distrib,← mul_expect,expect_sub_distrib, ← expect_mul, centered, zero_mul,sub_zero]
  field_simp

omit [Nonempty Y] in
lemma row_budget {A : Type} [Fintype A] [Nonempty A] {s : Bool}
    (hp : 1 < p) (hp' : p < 2) (U : A → X → ℝ)
    (hrow : ∀ u : X → ℝ, (𝔼 x, u x)^2 +
      (𝔼 y, (l * (𝔼 x, u x * (G.dens s x y - 1)))^2) ≤ (normp p u)^2) :
    ∑ i, weight Y i * normp p (fun x => row G s l (U x) i)^2 ≤ whole p U ^2 := by
  let cfg : Config := ⟨p,1/10,320,hp,hp',by norm_num,by norm_num,by norm_num⟩
  let F := fun i x => row G s l (U x) i
  have h := mixed (unif_law A) (weight Y) weight_nn F (fun x => normp Config.p (U x)) (by
    intro x; rw [wsum]; exact hrow (U x))
  rw [repeated] at h
  simp only [lp_eq_normp] at h
  exact h

lemma col_budget (v : (Fin (n+1) → Y) → ℝ) :
    ∑ i, weight Y i * normp 2 (fun y : Fin n → Y => col (fun j => v (Fin.cons j y)) i)^2 =
      normp 2 v ^ 2 := by
  simp only [np_sq,mul_expect,← expect_sum_comm,col_energy]
  rw [Balanced.Signed.mean_cons (fun y => v y ^ 2)]

lemma one_side (hg : Combinatorial G) (hp : threshold G < p) (hp2 : p < 2) :
    ∃ l : ℝ, 1 < l ∧ ∀ {n : ℕ} (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    weightedMass l (profile G (fun x y => u x * v y)) ≤ normp p u * normp 2 v := by
  let : Regular G := ((good_iff_combinatorial G).mpr hg).1
  obtain ⟨s,c,hc,hd⟩ := minority G
  obtain ⟨l,hl,hrow⟩ := hc_one hg hp hp2.le s
  have hl' := zero_lt_one.trans hl
  have hp1 := (threshold_least hg).1.1.trans_lt hp
  refine ⟨l,hl,?_⟩
  intro n u v
  induction n with
  | zero =>
    have h (Z : Type) [Fintype Z] (u : (Fin 0 → Z) → ℝ) {q : ℝ} (hq : 1 < q) :
        normp q u = |u default| := by
      simpa only [UnitCost.abs_norm] using (zero_norm hq (fun x => |u x|) (fun _ => abs_nonneg _) default)
    simp [weightedMass, Balanced.fourier, Balanced.chi, profile, h _ u hp1, h _ v (show (1:ℝ)<2 by norm_num),
      abs_mul, Subsingleton.elim (default : Mask 0) ∅]
  | succ n ih =>
    let U := fun (x : Fin n → X) i => u (Fin.cons i x)
    let V := fun (y : Fin n → Y) j => v (Fin.cons j y)
    let A := fun i x => row G s l (U x) i
    let B := fun i y => col (V y) i
    let F := fun i => profile G (fun x y => A i x * B i y)
    let f (i : Option Y) (z : Word (n+1)) := (if i = none then 1 else c (z 0)/l) * F i (Fin.tail z)
    have he : profile G (fun x y => u x * v y) = fun z => ∑ i, weight Y i * f i z := by
      funext z
      obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) => Bool).surjective z
      change profile G _ (Fin.cons b t) = ∑ i, weight Y i * f i (Fin.cons b t)
      rw [Arbitrary.Signed.profile_cons]
      change profile G (fun x y => 𝔼 i, 𝔼 j, U x i * V y j * G.dens b i j) t = _
      simp_rw [letter (hd b) hl']
      simp only [f,F,A,B,Fin.tail_cons,Fin.cons_zero,profile,sum_mul,expect_sum_comm,mul_expect,mul_assoc]
    have hm (i : Option Y) : weightedMass l (f i) ≤ weightedMass l (F i) := by
      cases i with
      | none =>
        rw [Arbitrary.Positive.mass_split l (f none) (F none) (fun _ => 0) (by intro b z; simp [f])]
        simp [weightedMass,Balanced.fourier]
      | some y =>
        simpa only [f,Option.some_ne_none,ite_false] using
          (mass_pre hl (fun b => c b/l) (fun b => by
            rw [abs_div,abs_of_pos hl']; exact div_le_div_of_nonneg_right (hc b) hl'.le) (F (some y)))
    have ha : ∑ i, weight Y i * normp p (A i)^2 ≤ normp p u ^ 2 := by
      rw [cons_norm]
      exact row_budget hp1 hp2 U hrow
    have hb : ∑ i, weight Y i * normp 2 (B i)^2 ≤ normp 2 v ^ 2 := (col_budget v).le
    rw [he]
    refine le_trans (Arbitrary.Positive.mass_sum hl'.le weight_nn f) (le_trans ?_
      ((weighted_cs _ (fun i => normp p (A i)) (fun i => normp 2 (B i)) weight_nn).trans
      (mul_le_mul (Real.sqrt_le_iff.mpr ⟨np_nn _ _,ha⟩) (Real.sqrt_le_iff.mpr ⟨np_nn _ _,hb⟩)
        (Real.sqrt_nonneg _) (np_nn _ _))))
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hm i).trans (ih _ _)) (weight_nn i)

lemma mono {a : ℝ} (ha : 0 ≤ a) (hl : a ≤ l) (f : Word n → ℝ) :
    weightedMass a f ≤ weightedMass l f :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hl _) (abs_nonneg _)

/-- A common radius for the two mixed estimates on all tensor powers. -/
theorem _root_.BaseLimit.mixed_hc (hg : Combinatorial G) (hp : threshold G < p) (hp2 : p ≤ 2) :
    ∃ l : ℝ, 1 < l ∧ ∀ {n : ℕ} (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ),
    weightedMass l (profile G (fun x y => u x * v y)) ≤ normp p u * normp 2 v ∧
    weightedMass l (profile G (fun x y => u x * v y)) ≤ normp 2 u * normp p v := by
  have h := (good_iff_combinatorial G).mpr hg
  let : Regular G := h.1
  have hf : Combinatorial G.flip :=
    (good_iff_combinatorial _).mp ⟨inferInstance, fun b => G.flip_connected b (h.2 b)⟩
  have ht := (threshold_least hg).1
  have hh : threshold G.flip ≤ threshold G := by
    refine (threshold_least hf).2 ⟨ht.1,ht.2.1,?_⟩
    intro b u v hu hv
    rw [expect_comm,mul_comm (normp _ u)]
    simp only [Gadget.flip_dens,mul_comm (u _)]
    exact ht.2.2 b v u hv hu
  obtain ⟨q,hq,hqp⟩ := exists_between hp
  have hq0 := zero_lt_one.trans (ht.1.trans_lt hq)
  obtain ⟨a,ha,ha'⟩ := one_side hg hq (hqp.trans_le hp2)
  obtain ⟨b,hb,hb'⟩ := one_side hf (hh.trans_lt hq) (hqp.trans_le hp2)
  have hc := lt_min ha hb
  have hc0 := (zero_lt_one.trans hc).le
  refine ⟨min a b,hc,?_⟩
  intro n u v
  constructor
  · exact (mono hc0 (min_le_left _ _) _).trans ((ha' u v).trans
      (mul_le_mul_of_nonneg_right (np_order u hq0 hqp.le) (np_nn _ _)))
  · have he : profile G (fun x y => u x * v y) = profile G.flip (fun y x => v y * u x) := by
      funext z
      unfold profile
      rw [expect_comm]
      simp only [Gadget.flip_dens,mul_comm (u _)]
    rw [he,mul_comm (normp _ u)]
    exact (mono hc0 (min_le_right _ _) _).trans ((hb' v u).trans
      (mul_le_mul_of_nonneg_right (np_order v hq0 hqp.le) (np_nn _ _)))

end Mixed
end BaseLimit
