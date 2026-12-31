import AvgClaim
import Recon.Stmt.Points

/-!
# The centred second moment of a vacuum reading after time damping
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T}
variable {v : T.H} {w : ∀ x, (D.F x).H}

def UnitMass (f : Test) : Prop :=
  ∫ x, f x = (1 : ℂ)

def Moment (D : Decomposition T) (z : D.Λ → ℂ) (c : ℂ) (b : ℝ) : Prop :=
  Integrable z D.μ ∧ (∫ a, z a ∂D.μ) = c ∧
    Integrable (fun a => ‖z a - c‖ ^ 2) D.μ ∧ (∫ a, ‖z a - c‖ ^ 2 ∂D.μ) ≤ b

def VacuumClaim : Prop :=
  ∀ {T : Theory} {D : Decomposition T}, Fields T → Decomposes D →
    ∀ {v w}, Smear D v w → ∀ f : Test, UnitMass f →
      Moment D (fun a => ⟪((D.F a).Ω : (D.F a).H),w a⟫_ℂ) ⟪(T.Ω : T.H),v⟫_ℂ
        (‖Band.smear T.U f (v - ⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H))‖ ^ 2)

#print axioms SectorMoments.UnitMass
#print axioms SectorMoments.Moment
#print axioms SectorMoments.VacuumClaim
end SectorMoments
