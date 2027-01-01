import ActualOrdinaryStationaryFullPhysicalJet432
import ActualOldSingleGridGaugeHistory432
import ActualOldOrdinarySclEllHistory432

/-! Actual OLD Wilson-start ordinary uncut physical stationary
two-jet, not hard-two metric. Preserve literal original predictor
K1/K2, physical curvature F1/F2, true signed-coordinate channel
normalization, prior complete C3 force and fixed active tree.
Only incoming ell is the correct old actual gauge history; the
linear normal equation uses these SAME actual old rows. Original
old gap/analytic/source bounds must prove validity and prices.
No hard2 numerical template substitution; native source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualFiniteSU2OverlapU01 (Site)
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualOldOrdinaryStationaryEllCoeff
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (z:LiftVector)(p q:HistTwo):ℝ:=
  actualPhysicalFourierCoefficient
    (restrictActualRealMomentum
      (actualOldOrdinaryEllSymbol432 gaugeHs row))
    z p q

def actualOldOrdinaryStationaryEll0
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (F:ActualOrdinaryFineCurvature N):ActualOrdinaryFineCurvature N:=
  fun e=>∑' z:LiftVector,∑ q:HistTwo,
    actualOldOrdinaryStationaryEllCoeff gaugeHs row z e.2.1 q*
      F (actualOrdinaryPeriodicLift e.1 z,q,e.2.2)

/-- Literal first derivative of the actual row's adjoint transport,
NOT an independently differentiated affine row coefficient. The
entire true lifted route enters the color bracket. -/
def actualOldOrdinaryStationaryEll1
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:FirstStationaryPotential N)(F:ActualOrdinaryFineCurvature N):
    ActualOrdinaryFineCurvature N:=
  fun e=>∑' z:LiftVector,∑ q:HistTwo,
    actualOldOrdinaryStationaryEllCoeff gaugeHs row z e.2.1 q*
      actualOrdinaryColorBracket
        (fun c=>actualStationaryLinearPathIntegral A c e.1 (canonicalRoute z))
        (fun c=>F (actualOrdinaryPeriodicLift e.1 z,q,c)) e.2.2

def actualOldOrdinaryStationaryReferenceE1
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)(B:FirstStationaryPotential M):
    ActualOrdinaryStationaryReferenceRow N M→ℝ:=
  let F1:=actualOrdinaryStationaryF1 A
  fun e=>match e with
  | .inl p=>Real.sqrt row.cdfine*F1 p
  | .inr (.inl p)=>actualOldOrdinaryStationaryEll0 gaugeHs row F1 p
  | .inr (.inr b)=>Real.sqrt step.κ*
      actualOrdinaryStationaryNoise1 step data cutF A B b

def actualOldOrdinaryStationaryReferenceE2
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)(B:FirstStationaryPotential M):
    ActualOrdinaryStationaryReferenceRow N M→ℝ:=
  let F1:=actualOrdinaryStationaryF1 A
  let F2:=actualOrdinaryStationaryF2 A
  fun e=>match e with
  | .inl p=>Real.sqrt row.cdfine*F2 p
  | .inr (.inl p)=>actualOldOrdinaryStationaryEll0 gaugeHs row F2 p+
      actualOldOrdinaryStationaryEll1 gaugeHs row A F1 p
  | .inr (.inr b)=>Real.sqrt step.κ*
      actualOrdinaryStationaryNoise2 step data cutF A B b

/-- Full original signed channel average of actual base and noise
action. Pullback carries literal oriented links and predecessor,
rather than choosing new shortest physical paths in a reoriented
term. On the actual unique analytic minimizing branch predictor
covariance identifies these with the same physical Q; no independent
tag draw. The stored C3 roster below is ALREADY channel averaged. -/
def actualOldOrdinaryStationaryE1
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)(B:FirstStationaryPotential M):
    ActualOrdinaryStationaryRow N M→ℝ:=
  fun i=>
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    actualOrdinaryStationaryChannelScale*
      actualOldOrdinaryStationaryReferenceE1 gaugeHs step row data cutF
        (actualOrdinarySignedPotential center i.1 A)
        (actualOrdinarySignedPotential 0 i.1 B) i.2

def actualOldOrdinaryStationaryE2
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)(B:FirstStationaryPotential M):
    ActualOrdinaryStationaryRow N M→ℝ:=
  fun i=>
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    actualOrdinaryStationaryChannelScale*
      actualOldOrdinaryStationaryReferenceE2 gaugeHs step row data cutF
        (actualOrdinarySignedPotential center i.1 A)
        (actualOrdinarySignedPotential 0 i.1 B) i.2

def actualOldOrdinaryStationaryLtree
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N):
    Matrix (ActualOrdinaryStationaryRow N M) (actualOrdinaryStationaryActive T) ℝ:=
  fun i j=>actualOldOrdinaryStationaryE1 gaugeHs step row data cutF
    (actualOrdinaryStationaryActiveUnit T j) 0 i

def actualOldOrdinaryStationaryHtree
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N):
    Matrix (actualOrdinaryStationaryActive T) (actualOrdinaryStationaryActive T) ℝ:=
  let L:=actualOldOrdinaryStationaryLtree gaugeHs step row data cutF T
  Lᵀ*L

/-- Actual old full uncut active normal solve. Do not import the
hard2-prefix analytic A0 as if it were the old one. The true
stationary quadratic is 1/2||L a+E1(0,B)||² on the fixed tree slice,
so its unique minimizer (under original old gap) is exactly this
physical normal equation. The old metric, true predictor and all
actual channel rows enter the same L. -/
def actualOldOrdinaryStationaryAlinear
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (B:FirstStationaryPotential M):FirstStationaryPotential N :=
  let L := actualOldOrdinaryStationaryLtree gaugeHs step row data cutF T
  let v := -((Lᵀ*L)⁻¹ *ᵥ (Lᵀ*ᵥ actualOldOrdinaryStationaryE1
    gaugeHs step row data cutF 0 B))
  fun e=>if h:e∈actualOrdinaryStationaryActive T then v ⟨e,h⟩ else 0

def actualOldOrdinaryStationaryForce2 {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record:Key→ActualOrdinaryClassicalC3Record N)
    (A:FirstStationaryPotential N)(B:FirstStationaryPotential M):
    actualOrdinaryStationaryActive T→ℝ:=
  let E1:=actualOldOrdinaryStationaryE1 gaugeHs step row data cutF A B
  let E2:=actualOldOrdinaryStationaryE2 gaugeHs step row data cutF A B
  let L:=actualOldOrdinaryStationaryLtree gaugeHs step row data cutF T
  fun j=>
    let H:=actualOrdinaryStationaryActiveUnit T j
    (∑ i,(L i j*E2 i+
      E1 i*(fderiv ℝ (fun t:ℝ=>
        actualOldOrdinaryStationaryE2 gaugeHs step row data cutF (A+t • H) B i) 0 1)))+
    actualOrdinaryClassicalC3ForceComplete record A H

def actualOldOrdinaryStationaryA2 {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record:Key→ActualOrdinaryClassicalC3Record N)(B:FirstStationaryPotential M):
    FirstStationaryPotential N:=
  let A:=actualOldOrdinaryStationaryAlinear gaugeHs step row data cutF T B
  let v:= -((actualOldOrdinaryStationaryHtree gaugeHs step row data cutF T)⁻¹ *ᵥ
    actualOldOrdinaryStationaryForce2 gaugeHs step row data cutF T record A B)
  fun e=>if h:e∈actualOrdinaryStationaryActive T then v ⟨e,h⟩ else 0

/-- Actual stationary physical field germ for measured graph/log
FIRST and SECOND derivatives. Inverse identity and weighted row
supplier are the actual tree-slice gap; the definition alone does
not assert nonzero determinant or analytic existence. -/
def actualOldOrdinaryStationaryFineGerm {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
    (record:Key→ActualOrdinaryClassicalC3Record N)(B:FirstStationaryPotential M):
    Paper.GaugeField N:=
  let A:=actualOldOrdinaryStationaryAlinear gaugeHs step row data cutF T B+
    actualOldOrdinaryStationaryA2 gaugeHs step row data cutF T record B
  fun e=>HeldHaar.ownerLink (actualFrameExpGroup (fun c=>A (e,c)))

/-- Native source direct specialization: chosen true original forest
is transported by the actual site/center equivalence before forming
the active fine slice. -/
def actualOldOrdinaryStationaryFineGermFromForest {Key:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(forest:ActualAuxiliaryForestPaths N.val)
    (record:Key→ActualOrdinaryClassicalC3Record N)(B:FirstStationaryPotential M):
    Paper.GaugeField N:=
  actualOldOrdinaryStationaryFineGerm gaugeHs step row data cutF
    (actualStationaryTreeFromNative step.L cutF forest) record B

end Step17Source.Occupied.Marked
