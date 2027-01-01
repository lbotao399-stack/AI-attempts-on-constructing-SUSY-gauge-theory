import Step05ActualRawTopPhysicalCovFaceFirst432
import ActualOrdinaryPositiveRowsSymbol432
import ActualOldBareHistoryDefinitionCore432

/-! Direct actual original ordinary uncut fine scalar Taylor
row on the genuine native RAW lattice. The archived old
actualOrdinaryStationaryF1/F2/F3/ColorBracket/PathQuadratic
modules are not reconstructed. The alternative uses only the
literal physical signed exp product coefficient and complete
actual ell lifted coefficient. No changed H or finite keep. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.HardTwo
def orderedFaceAxis (I:HistTwo)(j:Fin 2):Fin 4:=
  if j=0 then I.val.min' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))
  else I.val.max' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))
end Step17Source.Occupied.HardTwo
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

abbrev RawTopOrdinaryCoordinate432(N:ℕ+):Type:=Fin 4→ZMod N.val
abbrev RawTopOrdinarySignedChannel432:=Equiv.Perm (Fin 4)×(Fin 4→Bool)

/-- Literal same coordinate equivalence as the original actual
registered native root source, without its heavy analytic import. -/
def rawTopOrdinaryNativeCoord432(x:Site N.val):RawTopOrdinaryCoordinate432 N:=
  fun i=>ZMod.finEquiv N.val (coord x i)

def rawTopOrdinaryNativeOfCoord432(x:RawTopOrdinaryCoordinate432 N):Site N.val:=
  ((ZMod.finEquiv N.val).symm (x 0),(ZMod.finEquiv N.val).symm (x 1),
    (ZMod.finEquiv N.val).symm (x 2),(ZMod.finEquiv N.val).symm (x 3))

/-- Literal same actual old Wilson-start ell coefficient from
actualOldLiteralEllCoeff432, using source definitions directly
instead of importing competing contour proof module splits. -/
def rawTopOriginalEllCoeff432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(z:LiftVector)(a b:HistTwo):ℝ:=
  actualPhysicalFourierCoefficient (restrictActualRealMomentum
    (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot)) z a b

/-- Original Paper.siteEquiv coordinate formula at the actual cut:
ZMod.finEquiv native coord + cut + 1; no AP sign on gauge. -/
def rawTopOrdinaryCutCoord432(cut:RawTopOrdinaryCoordinate432 N)(x:Site N.val):
    RawTopOrdinaryCoordinate432 N:=
  fun i=>rawTopOrdinaryNativeCoord432 N x i+cut i+1

/-- One genuine signed coordinate affine map in the actual
ordinary native cut. Center is the original chosen integer
center, not the hard2 parent or reflection-equivariance claim. -/
def rawTopOrdinarySignedNativeSite432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(x:Site N.val):Site N.val:=
  rawTopOrdinaryNativeOfCoord432 N (fun j=>
    let i:=h.1.symm j
    center j+(if h.2 i then rawTopOrdinaryCutCoord432 N cut x i-center i
      else -(rawTopOrdinaryCutCoord432 N cut x i-center i))-cut j-1)

/-- The actual infinitesimal input of that SAME signed physical
field; negative read uses its actual positive predecessor. -/
def rawTopOrdinarySignedPotential432(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432)(A:RawTopPhysicalPotential432 N.val):
    RawTopPhysicalPotential432 N.val:=
  fun e c=>
    let x:=rawTopOrdinarySignedNativeSite432 N cut center h e.1
    let j:=h.1 e.2
    if h.2 e.2 then A (x,j) c else -A (retreat x j,j) c

def rawTopOrdinaryPhysicalFineTaylorF432(A:RawTopPhysicalPotential432 N.val)
    (e:Site N.val×HistTwo×Fin 3)(k:ℕ):ℝ:=
  rawTopPhysicalFaceCoeff432 A e.1
    (orderedFaceAxis e.2.1 0) (orderedFaceAxis e.2.1 1) k e.2.2

/-- Exact one full lifted original ordinary ell coefficient at
degree k, with the same real physical covariant leaf, all
integer shifts and true signed path endpoints retained. -/
def rawTopOrdinaryPhysicalFineTaylorE432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val)(e:Site N.val×HistTwo×Fin 3)(k:ℕ):ℝ:=
  ∑'z:LiftVector,∑q:HistTwo,
    rawTopOriginalEllCoeff432 gaugeHs row z e.2.1 q*
    rawTopPhysicalCovFaceCoeff432 A e.1 (canonicalRoute z)
      (orderedFaceAxis q 0) (orderedFaceAxis q 1) k e.2.2

def rawTopOrdinaryFineP3Channel432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val):ℝ:=
  ∑e:Site N.val×HistTwo×Fin 3,
    (row.cdfine*rawTopOrdinaryPhysicalFineTaylorF432 N A e 1*
      rawTopOrdinaryPhysicalFineTaylorF432 N A e 2+
    rawTopOrdinaryPhysicalFineTaylorE432 N gaugeHs row A e 1*
      rawTopOrdinaryPhysicalFineTaylorE432 N gaugeHs row A e 2)

def rawTopOrdinaryFineP4Channel432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val):ℝ:=
  (∑e:Site N.val×HistTwo×Fin 3,
      (row.cdfine*(rawTopOrdinaryPhysicalFineTaylorF432 N A e 1*
        rawTopOrdinaryPhysicalFineTaylorF432 N A e 3+
        (1/2:ℝ)*(rawTopOrdinaryPhysicalFineTaylorF432 N A e 2)^2)+
      rawTopOrdinaryPhysicalFineTaylorE432 N gaugeHs row A e 1*
        rawTopOrdinaryPhysicalFineTaylorE432 N gaugeHs row A e 3+
      (1/2:ℝ)*(rawTopOrdinaryPhysicalFineTaylorE432 N gaugeHs row A e 2)^2))+
    (row.cdfine/8)*∑e:Site N.val×HistTwo,
      (∑a:Fin 3,(rawTopOrdinaryPhysicalFineTaylorF432 N A (e.1,e.2,a) 1)^2)^2

/-- The true signed channels are the ordinary positive-axis
permutations and four independent sign choices. Average full
physical scalar degree exactly once before outgoing C3/C4. -/
def rawTopOrdinaryFineP3_432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)(A:RawTopPhysicalPotential432 N.val):ℝ:=
  (∑h:RawTopOrdinarySignedChannel432,
    rawTopOrdinaryFineP3Channel432 N gaugeHs row
      (rawTopOrdinarySignedPotential432 N cut center h A))/
    (Fintype.card RawTopOrdinarySignedChannel432:ℝ)

def rawTopOrdinaryFineP4_432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)(A:RawTopPhysicalPotential432 N.val):ℝ:=
  (∑h:RawTopOrdinarySignedChannel432,
    rawTopOrdinaryFineP4Channel432 N gaugeHs row
      (rawTopOrdinarySignedPotential432 N cut center h A))/
    (Fintype.card RawTopOrdinarySignedChannel432:ℝ)

end Step17Source.Occupied.Marked
