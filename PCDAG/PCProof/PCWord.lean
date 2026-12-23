import PCProof.PCBridge
import PCProof.PCSampler
import PCProof.PCConditional
import PCProof.PCCell

/-! # Input reindexing for the erasure channel -/
namespace PCAll.Channel
open Finset
noncomputable section

variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]

theorem reindexInput (e : X ≃ Y) {q : Y → ℝ} {K : Y → W → ℝ}
    (h : Contract q K) : Contract (fun x => q (e x)) (fun x => K (e x)) where
  ref := ⟨fun _ => h.ref.nn _,(e.sum_comp q).trans h.ref.total⟩
  kernel := fun x => h.kernel (e x)
  bound := by
    intro r hr hs
    let t := fun y => r (e.symm y)
    have ht : Law t := ⟨fun _ => hr.nn _,(e.symm.sum_comp r).trans hr.total⟩
    have h' := h.bound t ht (fun y hy => by simpa using hs (e.symm y) hy)
    have he : push (fun x => K (e x)) r = push K t := by
      funext w
      simpa [push,t] using e.sum_comp (fun y => t y * K y w)
    have hq : push (fun x => K (e x)) (fun x => q (e x)) = push K q := by
      funext w
      exact e.sum_comp (fun y => q y * K y w)
    have hk : kl r (fun x => q (e x)) = kl t q := by
      simpa [kl,t] using e.sum_comp (fun y => Removal.term (t y) (q y))
    rwa [he,hq,hk]

end
end PCAll.Channel
