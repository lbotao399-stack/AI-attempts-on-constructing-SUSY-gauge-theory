import ActualFlagshipBareJointP3Physical432

/-! Same actual centered physical bond's second logarithmic
coefficient, in ordered five-factor BCH form. This is the
coefficient target for the existing true normalized group germ,
not a new predictor. No cubic stationary solve is used to
form the second coefficient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFlagshipJointCenter2_432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(A:FirstStationaryPotential N)
    (y:Paper.Lattice M)(c:Fin 3):ℝ:=
  -(1/(step.L:ℝ)^(4*step.J))*∑ d:ActualFirstVariableOffsetChoice step.L step.J,
    (1/2:ℝ)*(iteratedFDeriv ℝ 2 (fun t:ℝ=>actualOrdinaryPredictorLieRead
      (actualOrdinaryRootedFrameGerm (data.patch y) (actualOrdinaryJointRoot432 step data y)
        (actualOrdinaryJointSample432 step data y d)
        (actualOrdinaryNativeStationaryPotential step.L cutF A) t) c) 0) (fun _=>1)

def actualFlagshipJointBondFirstFactors432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (A:FirstStationaryPotential N)(χ:ActualJointCoarseFrame432 M→ℝ)
    (b:ActualStationaryLink M):Fin 5→Fin 3→ℝ:=
  let y:=b.1
  let z:=y+Paper.unitStep b.2
  ![fun c=>χ (y,c),
    actualOrdinaryJointCenter1_432 step data cutF read A y,
    fun c=>actualOrdinaryStationaryQ1 step data cutF A (b,c),
    fun c=>-actualOrdinaryJointCenter1_432 step data cutF read A z c,
    fun c=>-χ (z,c)]

def actualFlagshipJointBondZ2_432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (A:FirstStationaryPotential N)(χ:ActualJointCoarseFrame432 M→ℝ):
    FirstStationaryPotential M:=
  fun e=>
    let b:=e.1
    let y:=b.1
    let z:=y+Paper.unitStep b.2
    let a:=actualFlagshipJointBondFirstFactors432 step data cutF read A χ b
    actualFlagshipJointCenter2_432 step data cutF A y e.2+
      actualOrdinaryStationaryQ2 step data cutF A e-
      actualFlagshipJointCenter2_432 step data cutF A z e.2+
      (1/2:ℝ)*(∑ i:Fin 5,∑ j:Fin 5,
        if i<j then actualOrdinaryColorBracket (a i) (a j) e.2 else 0)

theorem actualFlagshipJointBondZ1Factors432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (A:FirstStationaryPotential N)(χ:ActualJointCoarseFrame432 M→ℝ)
    (b:ActualStationaryLink M)(c:Fin 3):
    (∑ i:Fin 5,actualFlagshipJointBondFirstFactors432 step data cutF read A χ b i c)=
      actualOrdinaryJointZ1_432 step data cutF read (Sum.elim A χ) (b,c):=by
  simp [actualFlagshipJointBondFirstFactors432,actualOrdinaryJointZ1_432,
    actualOrdinaryJointCenteredQ1_432,Fin.sum_univ_succ]
  ring

def actualFlagshipJointNoise2Explicit432
    (step:ActualOrdinaryHistoryStep)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (A:FirstStationaryPotential N)(χ:ActualJointCoarseFrame432 M→ℝ)
    (B:FirstStationaryPotential M):FirstStationaryPotential M:=
  fun e=>-actualFlagshipJointBondZ2_432 step data cutF read A χ e-
    (1/2:ℝ)*actualOrdinaryColorBracket
      (fun c=>B (e.1,c))
      (fun c=>actualOrdinaryJointZ1_432 step data cutF read (Sum.elim A χ) (e.1,c)) e.2

end Step17Source.Occupied.Marked
