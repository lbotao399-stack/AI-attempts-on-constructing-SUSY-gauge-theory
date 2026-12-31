import HspClaim

/-!
# The Gram observable, its double word and the damped variance bound
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T} {m : ℕ}

def gram (F : Sector T) (h : Fin m → Test) (W V : T.L) : ℂ :=
  ∑ j, ⟪(F.field W (h j) F.Ω : F.H),(F.field V (h j) F.Ω : F.H)⟫_ℂ

def doubleWord (T : Theory) (W V : T.L) (f : Test) : List (T.L × Test) :=
  adj T [(W,f)] ++ [(V,f)]

def productVector (F : Sector T) (h : Fin m → Test) (W V : T.L) : F.H :=
  ∑ j, (word F (doubleWord T W V (h j)) : F.H)

def varianceBound (T : Theory) (h : Fin m → Test) (W V : T.L) (f : Test) : ℝ :=
  ‖Band.smear T.U f
    (productVector (whole T) h W V - gram (whole T) h W V • (T.Ω : T.H))‖ ^ 2

def VarianceClaim : Prop :=
  ∀ {T : Theory} {D : Decomposition T}, Fields T → Decomposes D →
    ∀ {m : ℕ} (h : Fin m → Test) (W V : T.L) (f : Test), UnitMass f →
      Moment D (fun a => gram (D.F a) h W V) (gram (whole T) h W V) (varianceBound T h W V f)

#print axioms SectorMoments.gram
#print axioms SectorMoments.doubleWord
#print axioms SectorMoments.productVector
#print axioms SectorMoments.varianceBound
#print axioms SectorMoments.VarianceClaim
end SectorMoments
