import B7ActualOldOrdinaryStationaryFullPhysicalJet432
import ActualOrdinaryStationaryNextQuarticResidual432
import B7ActualOldLoopC2PhysicalCoverRecord432

/-! Actual old original uncut stationary loop finite numerical
polynomials. Full OLD incoming ell and physical gauge rows,
prior C3/C4 complete same records, direct SU2 chord fourth
correction. Absolute chart used in the paired determinant/Haar
identity (coordinate Jacobian cancels at stationary point).
No selected cut window Csym or hard2 metric. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualOldOrdinaryStationaryEll2_432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:FirstStationaryPotential N)(F:ActualOrdinaryFineCurvature N):
    ActualOrdinaryFineCurvature N:=
  fun e=>∑' z:LiftVector,∑ q:HistTwo,
    let r:=canonicalRoute z
    let L1:=fun c=>actualStationaryLinearPathIntegral A c e.1 r
    let L2:=actualOrdinaryPathQuadratic A e.1 r
    let V:=fun c=>F (actualOrdinaryPeriodicLift e.1 z,q,c)
    actualOldOrdinaryStationaryEllCoeff gaugeHs row z e.2.1 q*
      (actualOrdinaryColorBracket L2 V e.2.2+
        (1/2:ℝ)*actualOrdinaryColorBracket L1
          (fun c=>actualOrdinaryColorBracket L1 V c) e.2.2)

def actualOldOrdinaryStationaryReferenceE3_432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)(B:FirstStationaryPotential M):
    ActualOrdinaryStationaryReferenceRow N M→ℝ:=
  let F1:=actualOrdinaryStationaryF1 A
  let F2:=actualOrdinaryStationaryF2 A
  let F3:=actualOrdinaryStationaryF3_432 A
  fun e=>match e with
  | .inl p=>Real.sqrt row.cdfine*F3 p
  | .inr (.inl p)=>actualOldOrdinaryStationaryEll0 gaugeHs row F3 p+
      actualOldOrdinaryStationaryEll1 gaugeHs row A F2 p+
      actualOldOrdinaryStationaryEll2_432 gaugeHs row A F1 p
  | .inr (.inr b)=>Real.sqrt step.κ*
      actualOrdinaryStationaryNoise3_432 step data cutF A B b

def actualOldOrdinaryStationaryE3_432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)(B:FirstStationaryPotential M):
    ActualOrdinaryStationaryRow N M→ℝ:=
  fun i=>
    let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    actualOrdinaryStationaryChannelScale*
      actualOldOrdinaryStationaryReferenceE3_432 gaugeHs step row data cutF
        (actualOrdinarySignedPotential center i.1 A)
        (actualOrdinarySignedPotential 0 i.1 B) i.2


variable (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
variable (row:ActualOrdinaryRowConstants)
variable (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
variable (cutF:Paper.Lattice N)(T:ActualStationaryPaperTree N)
variable {K2 K3 K4:Type}
variable (record2:K2→ActualOldLoopC2Record432 N)
variable (record3:K3→ActualOrdinaryClassicalC3Record N)
variable (record4:K4→ActualOrdinaryClassicalC4Record N)
local notation "V" => FirstStationaryPotential N × FirstStationaryPotential M
local notation "Act" => actualOrdinaryStationaryActive T
local notation "E1" => actualOldOrdinaryStationaryE1 gaugeHs step row data cutF
local notation "E2" => actualOldOrdinaryStationaryE2 gaugeHs step row data cutF
local notation "E3" => actualOldOrdinaryStationaryE3_432 gaugeHs step row data cutF
local notation "H0" => actualOldOrdinaryStationaryHtree gaugeHs step row data cutF T

def actualOldLoopAbsoluteCubic432(x:V):ℝ:=
  (∑ i:ActualOrdinaryStationaryRow N M,E1 x.1 x.2 i*E2 x.1 x.2 i)+
    actualOrdinaryClassicalC3LeadingComplete432 record3 x.1

def actualOldLoopAbsoluteQuartic432(x:V):ℝ:=
  (∑ i:ActualOrdinaryStationaryRow N M,
    E1 x.1 x.2 i*E3 x.1 x.2 i+(1/2:ℝ)*(E2 x.1 x.2 i)^2)+
    actualOrdinaryStationaryChordQuartic432 step row data cutF x.1 x.2+
    actualOrdinaryClassicalC3QuarticComplete432 record3 x.1+
    actualOrdinaryClassicalC4LeadingComplete432 record4 x.1

/-- Exact complete homogeneous polarization over numbered vectors. -/
def actualOldLoopPolarize432(d:ℕ)(F:V→ℝ)(x:Fin d→V):ℝ:=
  (∑ J:Finset (Fin d),(-1:ℝ)^(d-J.card)*F (∑ j∈J,x j))/(d.factorial:ℝ)

def actualOldLoopActiveUnit432(i:Act):V:=
  (actualOrdinaryStationaryActiveUnit T i,0)

def actualOldLoopAbsoluteH1_432(x1:V):Matrix Act Act ℝ:=
  fun i j=>6*actualOldLoopPolarize432 3
    (actualOldLoopAbsoluteCubic432 gaugeHs step row data cutF record3)
    ![actualOldLoopActiveUnit432 T i,actualOldLoopActiveUnit432 T j,x1]

def actualOldLoopAbsoluteH2_432(x1 x2:V):Matrix Act Act ℝ:=
  fun i j=>6*actualOldLoopPolarize432 3
      (actualOldLoopAbsoluteCubic432 gaugeHs step row data cutF record3)
      ![actualOldLoopActiveUnit432 T i,actualOldLoopActiveUnit432 T j,x2]+
    12*actualOldLoopPolarize432 4
      (actualOldLoopAbsoluteQuartic432 gaugeHs step row data cutF record3 record4)
      ![actualOldLoopActiveUnit432 T i,actualOldLoopActiveUnit432 T j,x1,x1]

def actualOldLoopC2LinearSlot432(r:ActualOldLoopC2Record432 N)
    (A:FirstStationaryPotential N)(j:Fin 2)(c:Fin 3):ℝ:=
  let p:=r.plane j
  actualStationaryLinearPathIntegral A c
    (actualOccupiedPaperRouteEnd r.root (r.route j))
    [.inl p.val.1,.inl p.val.2,.inr p.val.1,.inr p.val.2]

def actualOldLoopC2LeadingComplete432(A:FirstStationaryPotential N):ℝ:=
  ∑' k:K2,(record2 k).coeff*∑ c:Fin 3,
    actualOldLoopC2LinearSlot432 (record2 k) A 0 c*
      actualOldLoopC2LinearSlot432 (record2 k) A 1 c

/-- Exact finite stationary loop degree-two polynomial in the
ABSOLUTE physical tree coordinates. The old complete normal
solve and force2 provide A1,A2, including actual prior C3.
One true full H0 inverse, degree3/4 polarizations, paired Haar
+|A1|²/3 and inherited unscaled C2 once. -/
def actualOldLoopStationaryQuadratic432(B:FirstStationaryPotential M):ℝ:=
  let A1:=actualOldOrdinaryStationaryAlinear gaugeHs step row data cutF T B
  let A2:=actualOldOrdinaryStationaryA2 gaugeHs step row data cutF T record3 B
  let H1:=actualOldLoopAbsoluteH1_432 gaugeHs step row data cutF T record3 (A1,B)
  let H2:=actualOldLoopAbsoluteH2_432 gaugeHs step row data cutF T record3 record4 (A1,B) (A2,0)
  let P:=H0⁻¹*H1
  (1/2:ℝ)*(∑ i:Act,(H0⁻¹*H2) i i) -
    (1/4:ℝ)*(∑ i:Act,(P*P) i i) +
    (1/3:ℝ)*(∑ i:Act,(A1 i.val)^2)+
    actualOldLoopC2LeadingComplete432 record2 A1

/-- Exact finite precision matrix entry from the quadratic
coefficient, including two coincident unit directions.
The complete period-limit Fourier/strip source stays separate. -/
def actualOldLoopStationaryPrecision432(i j:ActualStationaryLink M×Fin 3):ℝ:=
  let P:=actualOldLoopStationaryQuadratic432 gaugeHs step row data cutF T record2 record3 record4
  let B:=actualOrdinaryOutputUnit432 i
  let C:=actualOrdinaryOutputUnit432 j
  P (B+C)-P B-P C

/-- True output kinetic quadratic on the APPENDED old physical
history, no noise and no loop term. Exact channel average. -/
def actualOldLoopOutputBaseQuadratic432(B:FirstStationaryPotential M):ℝ:=
  (∑ h:ActualOrdinaryStationaryChannel,
    let U:=actualOrdinarySignedPotential 0 h B
    let F:=actualOrdinaryStationaryF1 U
    let R:=actualOrdinaryOutputRowView432 row
    let E:=actualOldOrdinaryStationaryEll0 (gaugeHs++[step]) R F
    (1/2:ℝ)*∑ p:Paper.Lattice M×HistTwo×Fin 3,
      row.cdout*(F p)^2+(E p)^2)/
    (Fintype.card ActualOrdinaryStationaryChannel:ℝ)

def actualOldLoopOutputBasePrecision432(i j:ActualStationaryLink M×Fin 3):ℝ:=
  let P:=actualOldLoopOutputBaseQuadratic432 gaugeHs step row
  let B:=actualOrdinaryOutputUnit432 i
  let C:=actualOrdinaryOutputUnit432 j
  P (B+C)-P B-P C

end Step17Source.Occupied.Marked
