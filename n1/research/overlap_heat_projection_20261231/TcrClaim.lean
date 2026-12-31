import TexClaim

/-!
# Exact variances as infima and a criterion on any one decomposition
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

variable {T : Theory} {D : Decomposition T} {m : ℕ}
variable {V ι : Type} [AddCommGroup V] [Module ℂ V]

def spread (D : Decomposition T) (h : Fin m → Test) (W V : T.L) : ℝ :=
  ∫ a, ‖gram (D.F a) h W V - gram (whole T) h W V‖ ^ 2 ∂D.μ

def HeatSpreadClaim : Prop :=
  ∀ {T : Theory} {D : Decomposition T}, Fields T → T.U.SpectrumIn forwardCone → Decomposes D →
    ∀ {m : ℕ} (h : Fin m → Test) (W V : T.L) {κ}, Recon.IsHeat κ →
      Tendsto (fun t => varianceBound T h W V (κ t)) atTop (𝓝 (spread D h W V))

def InfimumClaim : Prop :=
  ∀ {T : Theory} {D : Decomposition T}, Fields T → T.U.SpectrumIn forwardCone → Decomposes D →
    ∀ {m : ℕ} (h : Fin m → Test) (W V : T.L),
      IsGLB {b | ∃ f, UnitMass f ∧ b = varianceBound T h W V f} (spread D h W V)

def Deviation (D : Decomposition T) (e : Basis ι ℂ V) (h : ℕ → Fin m → Test)
    (L : ℕ → V →ₗ[ℂ] T.L) : Prop :=
  ∀ i j, Tendsto (fun q => spread D (h q) (L q (e i)) (L q (e j))) atTop (𝓝 0)

def Criterion : Prop :=
  ∀ {T : Theory} {D : Decomposition T} {V ι : Type} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (e : Basis ι ℂ V) (h : ℕ → Fin m → Test) (L : ℕ → V →ₗ[ℂ] T.L),
    Fields T → T.U.SpectrumIn forwardCone → Decomposes D →
      (SmallVariance T e h L ↔ Deviation D e h L)

#print axioms HeatLimit.spread
#print axioms HeatLimit.HeatSpreadClaim
#print axioms HeatLimit.InfimumClaim
#print axioms HeatLimit.Deviation
#print axioms HeatLimit.Criterion
end HeatLimit
