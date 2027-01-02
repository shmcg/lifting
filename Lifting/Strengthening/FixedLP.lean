import Lifting.Strengthening.FixedFormulation
import Lifting.Strengthening.CliqueFarkas

/-! Apply the common affine Farkas theorem separately to every objective. -/
noncomputable section
namespace Arbitrary.Fixed
open Balanced (Word)

theorem lp_cert {n r : ℕ} {F : Word n → Word n → ℝ} {c : ℝ}
    (h : CommonLP r F c) : LPCert r (fun x b => c - F x b) := by
  obtain ⟨p,e,A,eqn,pt,L,hpt,hL,hbound⟩ := h
  have cert (b : Word n) := CliqueLP.farkas A eqn (L b) c
    ⟨pt (fun _ => false), hpt _⟩ (fun y hy hy' => hbound y hy hy' b)
  choose w η hw hη he using cert
  refine ⟨fun i x => A (pt x) i,fun i b => w b i,η,fun i x => (hpt x).2 i,
    fun i b => hw b i,hη,?_⟩
  intro x b
  simpa only [hL, mul_comm] using he b _ (hpt x).1

end Arbitrary.Fixed
