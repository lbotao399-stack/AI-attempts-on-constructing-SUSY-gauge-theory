import ActualExplicitClassicalGaugeCarrierJan02
import ActualFlagshipBareJointP4Physical432
import B7ActualOldOrdinaryStationaryFullPhysicalJet432

/-! Actual fresh gauge-only finite stationary one-loop quadratic
coefficient in absolute exponential tree coordinates. Polarization
is exact finite arithmetic; formal native replay and physical
period-limit/kinetic conversion remain separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix

def explicitGaugePolarizationJan02 {E:Type*}[AddCommMonoid E]
    (d:ℕ)(F:E→ℝ)(u:Fin d→E):ℝ:=
  (∑ S:Finset (Fin d),(-1:ℝ)^(d-S.card)*F (∑ i∈S,u i)) /
    (d.factorial:ℝ)

variable {N M:ℕ+}{Read I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (P:ActualExplicitClassicalGaugeCarrierJan02 N M Read I)
local notation "C"=>P.template.common
local notation "Tree"=>actualStationaryTreeFromNative C.gaugeStep.L C.cutF C.forest
local notation "Act"=>actualOrdinaryStationaryActive Tree
local notation "AB"=>FirstStationaryPotential N×FirstStationaryPotential M
local notation "H0"=>actualOldOrdinaryStationaryHtree C.gaugeHs C.gaugeStep
  C.row C.data C.cutF Tree

def actualExplicitGaugePrior4Jan02 (p:ActualClassicalC4CoverKey432 N×ActualStationaryHChannel):
    ActualOrdinaryClassicalC4Record N:=
  actualFlagshipBareRectWilsonPrior4_432 P.topRow P.topMeshes P.before p

/-- Physical joint polynomial restricted to the root-fixed tree slice,
coarse frame coordinate χ=0. Original direct signed predictor
covariance and physical S3/P3 equality are mathematical receipts. -/
def actualExplicitGaugeS3Jan02(x:AB):ℝ:=
  actualFlagshipBareJointP3_432 C.gaugeHs C.gaugeStep C.row C.data C.cutF
    C.priorC3 (Sum.elim x.1 (fun _=>0)) x.2

def actualExplicitGaugeS4Jan02(x:AB):ℝ:=
  actualFlagshipBareJointP4_432 C.gaugeHs C.gaugeStep C.row C.data C.cutF
    C.priorC3 (actualExplicitGaugePrior4Jan02 P)
    (Sum.elim x.1 (fun _=>0)) x.2

def actualExplicitGaugeTreeA1Jan02(B:FirstStationaryPotential M):
    FirstStationaryPotential N:=
  actualOldOrdinaryStationaryAlinear C.gaugeHs C.gaugeStep C.row C.data C.cutF Tree B

def actualExplicitGaugeTreeA2Jan02(B:FirstStationaryPotential M):
    FirstStationaryPotential N:=
  actualOldOrdinaryStationaryA2 C.gaugeHs C.gaugeStep C.row C.data C.cutF Tree
    C.priorC3 B

def actualExplicitGaugeCombinedUnitJan02(j:Act):AB:=
  (actualOrdinaryStationaryActiveUnit Tree j,0)

def actualExplicitGaugeLoopH1Jan02(B:FirstStationaryPotential M):
    Matrix Act Act ℝ:=
  fun i j=>6*explicitGaugePolarizationJan02 3 (actualExplicitGaugeS3Jan02 P)
    ![(actualExplicitGaugeTreeA1Jan02 P B,B),
      actualExplicitGaugeCombinedUnitJan02 P i,actualExplicitGaugeCombinedUnitJan02 P j]

def actualExplicitGaugeLoopH2Jan02(B:FirstStationaryPotential M):
    Matrix Act Act ℝ:=
  fun i j=>12*explicitGaugePolarizationJan02 4 (actualExplicitGaugeS4Jan02 P)
    ![(actualExplicitGaugeTreeA1Jan02 P B,B),(actualExplicitGaugeTreeA1Jan02 P B,B),
      actualExplicitGaugeCombinedUnitJan02 P i,actualExplicitGaugeCombinedUnitJan02 P j]+
    6*explicitGaugePolarizationJan02 3 (actualExplicitGaugeS3Jan02 P)
    ![(actualExplicitGaugeTreeA2Jan02 P B,0),
      actualExplicitGaugeCombinedUnitJan02 P i,actualExplicitGaugeCombinedUnitJan02 P j]

/-- Physical (negative-log) quadratic loop seed: determinant of
coordinate Hessian plus actual normalized Haar density correction.
No inherited loop or kinetic subtraction repeated here. -/
def actualExplicitGaugeLoopFiniteJetJan02(B:FirstStationaryPotential M):ℝ:=
  let R:=H0⁻¹
  let V1:=actualExplicitGaugeLoopH1Jan02 P B
  let V2:=actualExplicitGaugeLoopH2Jan02 P B
  (1/2:ℝ)*Matrix.trace (R*V2)-(1/4:ℝ)*Matrix.trace (R*V1*R*V1)+
    (1/3:ℝ)*∑j:Act,(actualExplicitGaugeTreeA1Jan02 P B j.1)^2

end Step17Source.Occupied.Marked
