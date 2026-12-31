import ActualFlagshipBarePhysicalP3ForceWard432
import ActualFlagshipBareCompletedWardUniform432
import ActualFlagshipBareC3Chronological432

/-! Literal ordinary-only physical P4 rebind. Actual bare inherited
ell; actual same centered physical normalized noise; full older
C3 fourth coefficient and C4 leading coefficient. No hard-two
history, no independent new fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFlagshipBareEll2432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:FirstStationaryPotential N)(F:ActualOrdinaryFineCurvature N):
    ActualOrdinaryFineCurvature N:=
  fun e=>∑' z:LiftVector,∑ q:HistTwo,
    let r:=canonicalRoute z
    let L1:=fun c=>actualStationaryLinearPathIntegral A c e.1 r
    let L2:=actualOrdinaryPathQuadratic A e.1 r
    let V:=fun c=>F (actualOrdinaryPeriodicLift e.1 z,q,c)
    actualFlagshipBareEllCoeff432 gaugeHs row z e.2.1 q*
      (actualOrdinaryColorBracket L2 V e.2.2+
       (1/2:ℝ)*actualOrdinaryColorBracket L1
         (fun c=>actualOrdinaryColorBracket L1 V c) e.2.2)

def actualFlagshipBareFineQuarticAtCenter432
    (gaugeHs:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(center:Paper.Lattice N)
    (A:FirstStationaryPotential N):ℝ:=
  (∑ h:ActualOrdinaryStationaryChannel,
    let Ah:=actualOrdinarySignedPotential center h A
    let F1:=actualOrdinaryStationaryF1 Ah
    let F2:=actualOrdinaryStationaryF2 Ah
    let F3:=actualOrdinaryStationaryF3_432 Ah
    let E1:=actualFlagshipBareEll0432 gaugeHs row F1
    let E2:=fun p=>actualFlagshipBareEll0432 gaugeHs row F2 p+
      actualFlagshipBareEll1432 gaugeHs row Ah F1 p
    let E3:=fun p=>actualFlagshipBareEll0432 gaugeHs row F3 p+
      actualFlagshipBareEll1432 gaugeHs row Ah F2 p+
      actualFlagshipBareEll2432 gaugeHs row Ah F1 p
    (∑ p:Paper.Lattice N×HistTwo×Fin 3,
      row.cdfine*(F1 p*F3 p+(1/2:ℝ)*(F2 p)^2)+
      E1 p*E3 p+(1/2:ℝ)*(E2 p)^2)+
    (row.cdfine/8)*∑ p:Paper.Lattice N×HistTwo,
      (∑ c:Fin 3,F1 (p.1,p.2,c)^2)^2)/
    (Fintype.card ActualOrdinaryStationaryChannel:ℝ)

def actualFlagshipBareJointP4_432 {K3 K4:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)
    (record3:K3→ActualOrdinaryClassicalC3Record N)
    (record4:K4→ActualOrdinaryClassicalC4Record N)
    (v:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M):ℝ:=
  let A:FirstStationaryPotential N:=fun e=>v (.inl e)
  let χ:ActualJointCoarseFrame432 M→ℝ:=fun e=>v (.inr e)
  let n1:=actualOrdinaryJointNoiseJet432 step data cutF A χ B 0
  let n2:=actualOrdinaryJointNoiseJet432 step data cutF A χ B 1
  let n3:=actualOrdinaryJointNoiseJet432 step data cutF A χ B 2
  let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  actualFlagshipBareFineQuarticAtCenter432 gaugeHs row center A+
    step.κ*(∑ b:ActualStationaryLink M×Fin 3,n1 b*n3 b+(1/2:ℝ)*(n2 b)^2)+
    (step.κ/8)*(∑ b:ActualStationaryLink M,(∑ c:Fin 3,(n1 (b,c))^2)^2)+
    actualOrdinaryClassicalC3QuarticComplete432 record3 A+
    actualOrdinaryClassicalC4LeadingComplete432 record4 A

/-- Exact physical joint stationary quartic coefficient. Its
first argument to P4 is the ordinary-only A0; cubic force and
completed Q are the same actual bare rows. Actual Ward and
negative horizontal solve justify this exchange. -/
def actualFlagshipBareJointOutputQuartic432 {K3 K4:Type}
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (record3:K3→ActualOrdinaryClassicalC3Record N)
    (record4:K4→ActualOrdinaryClassicalC4Record N)
    (B:FirstStationaryPotential M):ℝ:=
  let v:=actualFlagshipBareStationaryTangent432 gaugeHs step B
  let f:=actualFlagshipBareJointStationaryForce432 gaugeHs step row data cutF record3 B
  let Q:=actualFlagshipBareJointCompletedQ432 gaugeHs step row data cutF read
  actualFlagshipBareJointP4_432 gaugeHs step row data cutF record3 record4 v B-
    (1/2:ℝ)*dotProduct f (Q⁻¹ *ᵥ f)

def actualFlagshipBareOutputBaseQuartic432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(B:FirstStationaryPotential M):ℝ:=
  actualFlagshipBareFineQuarticAtCenter432 (gaugeHs++[step])
    (actualOrdinaryOutputRowView432 row) 0 B

end Step17Source.Occupied.Marked
