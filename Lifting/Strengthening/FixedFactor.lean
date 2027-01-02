import Lifting.Strengthening.FixedLP
import Lifting.Strengthening.FixedSeparate

/-! The formulation-to-factorization direction for both affine models. -/
namespace Arbitrary.Fixed

theorem factorization : FormulationFactorization := by
  intro n r F c
  exact ⟨lp_cert,sdp_cert⟩

end Arbitrary.Fixed
