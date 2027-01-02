import Lifting.Analytic.InfoOpt

/-! Splitting a Boolean word into k blocks, and projecting expansions onto
one block while all other blocks are held at the reference word. -/
noncomputable section
namespace Pointwise
open Balanced (Word)
open Balanced.Positive Arbitrary Real Finset
open scoped Classical BigOperators
variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ}

def blocks (k n : ℕ) (T : Type) : (Fin (k*n) → T) ≃ (Fin k → Fin n → T) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl T)).trans (Equiv.curry _ _ _)

def repeatWord (k : ℕ) (z : Word n) : Word (k*n) :=
  (blocks k n Bool).symm (fun _ => z)

def copies (k : ℕ) (u : (Fin n → X) → ℝ) (x : Fin (k*n) → X) : ℝ :=
  ∏ i : Fin k, u (blocks k n X x i)

def density (G : Gadget X Y) (z : Word n) (x : Fin n → X) (y : Fin n → Y) :=
  ∏ j, G.dens (z j) (x j) (y j)

lemma block_prod (f : Fin (k*n) → ℝ) :
    (∏ i, f i) = ∏ i : Fin k, ∏ j : Fin n, f (finProdFinEquiv (i,j)) :=
  (Fintype.prod_equiv finProdFinEquiv (fun q : Fin k × Fin n => f (finProdFinEquiv q))
    f (fun _ => rfl)).symm.trans (Fintype.prod_prod_type _)

lemma block_sum (f : Fin (k*n) → ℕ) :
    (∑ i, f i) = ∑ i : Fin k, ∑ j : Fin n, f (finProdFinEquiv (i,j)) :=
  (Fintype.sum_equiv finProdFinEquiv (fun q : Fin k × Fin n => f (finProdFinEquiv q))
    f (fun _ => rfl)).symm.trans (Fintype.sum_prod_type _)

lemma block_density (G : Gadget X Y) (w : Word (k*n))
    (x : Fin (k*n) → X) (y : Fin (k*n) → Y) :
    density G w x y = ∏ i : Fin k,
      density G (blocks k n Bool w i) (blocks k n X x i) (blocks k n Y y i) := by
  unfold density
  exact block_prod _

lemma block_profile (G : Gadget X Y) (w : Word (k*n))
    (u : (Fin n → X) → ℝ) (v : (Fin n → Y) → ℝ) :
    profile G (fun x y => copies k u x * copies k v y) w =
      ∏ i : Fin k, profile G (fun x y => u x * v y) (blocks k n Bool w i) := by
  let F := fun (i : Fin k) x y => (u x * v y) * density G (blocks k n Bool w i) x y
  change (𝔼 x, 𝔼 y, copies k u x * copies k v y * density G w x y) =
    ∏ i, 𝔼 x, 𝔼 y, F i x y
  rw [← Balanced.Signed.tensorMean (fun i x => 𝔼 y, F i x y)]
  refine Fintype.expect_equiv (blocks k n X) _ _ fun x => ?_
  rw [← Balanced.Signed.tensorMean (fun i y => F i (blocks k n X x i) y)]
  refine Fintype.expect_equiv (blocks k n Y) _ _ fun y => ?_
  simp only [copies,block_density, F,prod_mul_distrib]

lemma block_cube (s : Pattern (k*n)) (w : Word (k*n)) :
    cube s w = ∏ i : Fin k,
      cube (blocks k n (Option Bool) s i) (blocks k n Bool w i) :=
  block_prod _

lemma block_width (s : Pattern (k*n)) :
    (width s : ℝ) = ∑ i : Fin k, (width (blocks k n (Option Bool) s i) : ℝ) := by
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (block_sum _)

lemma min_block {f : Word n → ℝ} {z : Word n} {c : Pattern n → ℝ} (hz : 0 < f z)
    (ho : ∀ b, represents f b → price z c ≤ price z b) {d : Pattern (k*n) → ℝ}
    (hd : represents (fun w => ∏ i : Fin k, f (blocks k n Bool w i)) d) :
    (k:ℝ) * (f z)^(k-1) * price z c ≤ price (repeatWord k z) d := by
  let S := fun (i : Fin k) (s : Pattern (k*n)) => blocks k n (Option Bool) s i
  have he (i : Fin k) : price z c * (f z)^(k-1) ≤
      ∑ s, (width (S i s) : ℝ) * (d s * cube s (repeatWord k z)) := by
    let a := fun s => d s * ∏ j ∈ univ.erase i, cube (S j s) z
    have ha : ∀ s, 0 ≤ a s := fun s =>
      mul_nonneg (hd.1 _) (prod_nonneg fun j _ => cube_nn _ _)
    have hf (w : Word n) : f w * (f z)^(k-1) = ∑ s, a s * cube (S i s) w := by
      let v : Fin k → Word n := fun j => if j = i then w else z
      have h := hd.2 ((blocks k n Bool).symm v)
      simp only [block_cube, Equiv.apply_symm_apply] at h
      have h₁ (F : Fin k → Word n → ℝ) :
          (∏ j, F j (v j)) = F i w * ∏ j ∈ univ.erase i, F j z := by
        rw [← mul_prod_erase _ _ (mem_univ i)]
        simp only [v, ite_true]
        congr 1
        exact prod_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]
      rw [h₁ (fun _ => f), prod_const] at h
      simp only [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
      rw [h]
      refine sum_congr rfl fun s _ => ?_
      change d s * (∏ j, cube (S j s) (v j)) = _
      rw [h₁ (fun j => cube (S j s))]
      unfold a
      ring
    refine (optimal_scale ho (S i) a ha (pow_pos hz _) hf).trans_eq ?_
    refine sum_congr rfl fun s _ => ?_
    rw [block_cube]
    simp only [repeatWord,Equiv.apply_symm_apply]
    change _ = _ * (d s * ∏ j, cube (S j s) z)
    rw [← mul_prod_erase _ (fun j => cube (S j s) z) (mem_univ i)]
    unfold a
    ring
  have h := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_comm] at h
  convert h using 1
  · ring
  · unfold price
    exact sum_congr rfl fun s _ => by rw [block_width, sum_mul]

end Pointwise
