import ThtClaim

/-!
# The exact second moment of a vacuum reading in any decomposition
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

open SectorMoments
variable {T : Theory} {D : Decomposition T}
variable {v : T.H} {w : ∀ x, (D.F x).H}

def amplitude (D : Decomposition T) (w : ∀ x, (D.F x).H) (x : D.Λ) : ℂ :=
  ⟪((D.F x).Ω : (D.F x).H),w x⟫_ℂ

def Square (D : Decomposition T) (w : ∀ x, (D.F x).H) (b : ℝ) : Prop :=
  Integrable (fun x => ‖amplitude D w x‖ ^ 2) D.μ ∧
    (∫ x, ‖amplitude D w x‖ ^ 2 ∂D.μ) = b

def ProjectedClaim : Prop :=
  ∀ {T : Theory} {D : Decomposition T}, Fields T → T.U.SpectrumIn forwardCone → Decomposes D →
    ∀ {v w}, Smear D v w → ∀ {z}, Projects T.U v z → Square D w (‖z‖ ^ 2)

def VarianceIdentity : Prop :=
  ∀ {T : Theory} {D : Decomposition T}, Fields T → T.U.SpectrumIn forwardCone → Decomposes D →
    ∀ {m : ℕ} (h : Fin m → Test) (W V : T.L) {z : T.H},
      Projects T.U (productVector (whole T) h W V) z →
      (∫ a, ‖gram (D.F a) h W V - gram (whole T) h W V‖ ^ 2 ∂D.μ) =
        ‖z‖ ^ 2 - ‖gram (whole T) h W V‖ ^ 2

#print axioms HeatLimit.amplitude
#print axioms HeatLimit.Square
#print axioms HeatLimit.ProjectedClaim
#print axioms HeatLimit.VarianceIdentity
end HeatLimit
