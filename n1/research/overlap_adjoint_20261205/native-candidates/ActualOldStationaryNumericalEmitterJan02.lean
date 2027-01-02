import ActualStationaryCoverLiftEmitterJan02
import ActualOriginalImmutableFlatAgreementJan02

/-! Direct current measured stationary numerical jet emitter,
using the actual old one-site stationary field, the actual
variable-width source and previous measured data. Lift and
physical mark coordinates are not identified before the
complete actual path derivative is taken. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.ActualOldStationaryNumericalEmitterJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.OriginalMeasuredVariableGraphJan02
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

variable {N M:ℕ+}{Read Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualOldMeasuredStationaryState N M Read Key I)
local notation "C" => T.template.common

/-- Same actual physical stationary fine/coarse germ used in
the old measured reference. On the strict identity germ all
repair/mask/clip are inactive, so the two fine fields coincide.
An actual same-raw/stationary patch receipt is required. -/
def actualOldStationaryVariableReferenceGin (B:FirstStationaryPotential M):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  (measuredToHistory C.Gin).incomingBank C.spinStep (T.template.X0 B)
    C.spinCutF C.spinReadX C.a

def actualOldStationaryVariableReferenceGraph
    (G:ActualOrdinaryStationaryData M)(B:FirstStationaryPotential M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  let X0:=T.template.X0 B
  let W0:=T.template.W0 B
  let Gin:=actualOldStationaryVariableReferenceGin T B
  let Gout:=(measuredToHistory G).bank W0 C.spinCutC C.spinReadC C.spinStep.L C.a
  actualHistoryOrdinaryGraph C.gaugeStep C.gaugeHs.reverse X0 X0 W0
    C.spinCutF C.spinCutC C.η C.K C.a C.spinReadX C.spinReadX C.spinReadC Gin Gout 0

/-- First-generation source with existing complete output label
roster at zero coefficient. The preceding measured Gin remains
the actual one. No independent incoming reference fit. -/
def actualOldStationaryVariableReferenceGraphFirst
    (G:ActualOrdinaryStationaryData M)(B:FirstStationaryPotential M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  let X0:=T.template.X0 B
  let W0:=T.template.W0 B
  let Gin:=actualOldStationaryVariableReferenceGin T B
  let Gout:=((measuredToHistory G).bank W0 C.spinCutC C.spinReadC C.spinStep.L C.a).scale 0
  actualHistoryOrdinaryGraph C.gaugeStep C.gaugeHs.reverse X0 X0 W0
    C.spinCutF C.spinCutC C.η C.K C.a C.spinReadX C.spinReadX C.spinReadC Gin Gout 0

def actualOldStationaryVariableReferenceContour (B:FirstStationaryPotential M):
    ActualRootContourPathFamily (SpinCompression N M) Read :=
  actualHistoryOrdinaryContour C.gaugeStep C.gaugeHs.reverse
    (T.template.X0 B) (T.template.X0 B) (T.template.W0 B)
    C.spinCutF C.spinCutC C.η C.K C.a C.spinReadX C.spinReadX C.spinReadC
    (actualOldStationaryVariableReferenceGin T B) 0

abbrev PhysicalPotentialMark (M:ℕ+) := (Paper.Lattice M×Fin 4)×Fin 3

def actualPhysicalPotentialBasis (e:PhysicalPotentialMark M):FirstStationaryPotential M :=
  fun q=>if q=e then 1 else 0

/-- Direct actual numerical per-path derivative. The identical
fixed native path type has literal shape rfl; this is NOT a
derivative of the already-periodized signed matrix entry. -/
def actualFirstGraphPathJet
    (G:ActualOrdinaryStationaryData M)(i j:SpinSite M)
    (p:(actualOldStationaryVariableReferenceGraphFirst T G 0).Path i j)
    (e:PhysicalPotentialMark M)(c d:Fin 3):ℂ :=
  fderiv ℝ (fun B:FirstStationaryPotential M=>
    (actualOldStationaryVariableReferenceGraphFirst T G B).coeff i j p c d)
    0 (actualPhysicalPotentialBasis e)

/-- This second jet uses the entire already constructed lower
curvature graph G, projected by the actual coarse H inside the
native graph source. Individual paths need not have zero first
derivative; the complete chosen lifted fiber does. -/
def actualSecondGraphPathJet
    (G:ActualOrdinaryStationaryData M)(i j:SpinSite M)
    (p:(actualOldStationaryVariableReferenceGraph T G 0).Path i j)
    (e f:PhysicalPotentialMark M)(c d:Fin 3):ℂ :=
  (1/2:ℂ)*fderiv ℝ (fun B:FirstStationaryPotential M=>
    fderiv ℝ (fun D:FirstStationaryPotential M=>
      (actualOldStationaryVariableReferenceGraph T G D).coeff i j p c d)
      B (actualPhysicalPotentialBasis e))
    0 (actualPhysicalPotentialBasis f)

/-- Exact finite selected first derivative per true endpoint
lift and original single physical potential mark. The countable
full value is the absolutely convergent limit of these nested
finite keeps. -/
def actualFirstLiftedMeasuredCoeff
    (G:ActualOrdinaryStationaryData M)(i j:SpinSite M)
    (keep:Finset ((actualOldStationaryVariableReferenceGraphFirst T G 0).Path i j))
    (l:LiftVector)(e:PhysicalPotentialMark M)(c d:Fin 3):ℂ :=
  ∑p∈keep,if (actualOldStationaryVariableReferenceGraphFirst T G 0).lift i j p=l
    then actualFirstGraphPathJet T G i j p e c d else 0

def actualSecondLiftedMeasuredCoeff
    (G:ActualOrdinaryStationaryData M)(i j:SpinSite M)
    (keep:Finset ((actualOldStationaryVariableReferenceGraph T G 0).Path i j))
    (l:LiftVector)(e f:PhysicalPotentialMark M)(c d:Fin 3):ℂ :=
  ∑p∈keep,if (actualOldStationaryVariableReferenceGraph T G 0).lift i j p=l
    then actualSecondGraphPathJet T G i j p e f c d else 0


/-- Graph bank lift is recorded in common fine units. The true
coarse lift is its exact quotient by L on the actual nonzero
coarse endpoint path. AP is the actual endpoint seam character;
the original cut/stride-compatible source must certify that
the path product contains exactly this phase, no second sign. -/
def actualGraphLiftAP (i:SpinSite M)(l:LiftVector):ℂ :=
  actualOccupiedPaperAP C.spinCutC i.1
    (canonicalRoute (fun μ=>l μ/(C.gaugeStep.L:ℤ)))

def actualFirstPeriodicLiftedMeasuredCoeff
    (G:ActualOrdinaryStationaryData M)(i j:SpinSite M)
    (keep:Finset ((actualOldStationaryVariableReferenceGraphFirst T G 0).Path i j))
    (l:LiftVector)(e:PhysicalPotentialMark M)(c d:Fin 3):ℂ :=
  actualGraphLiftAP T i l * actualFirstLiftedMeasuredCoeff T G i j keep l e c d

def actualSecondPeriodicLiftedMeasuredCoeff
    (G:ActualOrdinaryStationaryData M)(i j:SpinSite M)
    (keep:Finset ((actualOldStationaryVariableReferenceGraph T G 0).Path i j))
    (l:LiftVector)(e f:PhysicalPotentialMark M)(c d:Fin 3):ℂ :=
  actualGraphLiftAP T i l * actualSecondLiftedMeasuredCoeff T G i j keep l e f c d

/-- Literal relative logarithm on the very same actual numerical
contour family at B and zero. The contour path type is fixed,
with its actual original same-shape receipt. The reference
contour at zero is the actual flat zero-wave stationary one. -/
def actualStationaryScalarContourPath
    (lo hi:ℝ)(B:FirstStationaryPotential M)
    (p:ActualPhysicalContourRootKey (actualOldStationaryVariableReferenceContour T B)):ℂ :=
  actualPhysicalContourScalarPath
    (actualOldStationaryVariableReferenceContour T B)
    (actualOldStationaryVariableReferenceContour T 0)
    (fun _=>Equiv.refl _) lo hi p

def actualStationaryScalarPathJet2 (lo hi:ℝ)
    (p:ActualPhysicalContourRootKey (actualOldStationaryVariableReferenceContour T 0))
    (e f:PhysicalPotentialMark M):ℂ :=
  (1/2:ℂ)*fderiv ℝ (fun B:FirstStationaryPotential M=>
    fderiv ℝ (fun D:FirstStationaryPotential M=>
      actualStationaryScalarContourPath T lo hi D p)
    B (actualPhysicalPotentialBasis e))
  0 (actualPhysicalPotentialBasis f)

/-- Restore periodic reference phase for the actual compressed
root and entire original lifted closed contour path. In
particular a path with nonzero winding is not set equal to
the zero-lift path. -/
def actualStationaryScalarPathAP
    (p:ActualPhysicalContourRootKey (actualOldStationaryVariableReferenceContour T 0)):ℂ :=
  actualOccupiedPaperAP C.spinCutF (actualSpinCompressionFineSite C.gaugeStep.L p.1)
    (canonicalRoute (((actualOldStationaryVariableReferenceContour T 0).bank 0).lift p.1 p.1 p.2))

/-- Finite measured compression-log piece at its original
coarse root, each compressed root assigned once. The old
incoming I and unit metric moment are additional actual
separate source terms with the original signed ledger. -/
def actualStationaryScalarPeriodicRootJet2 (lo hi:ℝ)
    (keep:Finset (ActualPhysicalContourRootKey (actualOldStationaryVariableReferenceContour T 0)))
    (o:Paper.Lattice M)(e f:PhysicalPotentialMark M):ℂ :=
  ∑p∈keep,if actualCompressionRootParent C.gaugeStep.L p.1=o
    then actualStationaryScalarPathAP T p*actualStationaryScalarPathJet2 T lo hi p e f
    else 0

end Step17Source.Occupied.ActualOldStationaryNumericalEmitterJan02
end
#print axioms Step17Source.Occupied.ActualOldStationaryNumericalEmitterJan02.actualFirstGraphPathJet
#print axioms Step17Source.Occupied.ActualOldStationaryNumericalEmitterJan02.actualSecondGraphPathJet
#print axioms Step17Source.Occupied.ActualOldStationaryNumericalEmitterJan02.actualFirstLiftedMeasuredCoeff
#print axioms Step17Source.Occupied.ActualOldStationaryNumericalEmitterJan02.actualSecondLiftedMeasuredCoeff

#print axioms Step17Source.Occupied.ActualOldStationaryNumericalEmitterJan02.actualStationaryScalarPeriodicRootJet2
