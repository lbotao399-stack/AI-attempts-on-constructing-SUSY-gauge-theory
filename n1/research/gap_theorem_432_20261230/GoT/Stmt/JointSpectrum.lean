import GoT.Lib.Spectral

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology

namespace GoT

/-- Energy and momentum have a joint spectral measure on the forward cone, covariant under Lorentz maps.
Upstream takes this as data (`JointInterior`; `JointSpectrum` on the assembly branch). [Xu C.1] -/
def Stmt.JointSpectrum : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareRep H), U.SpectrumIn forwardCone → Nonempty U.Calculus

end GoT
