import ActualOldNativeRawUniformMinCoherent432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
/-- Original separate public threshold names are definitionally the
same single chosen uniform threshold, not two fitted radii. -/
def actualOldNativeRawBorelUniformRadius432:ℝ:=
  Classical.choose actualOldNativeUniformThresholdChoose432
def actualOldNativeRawBorelUniformThreshold432:ℝ:=
  Classical.choose (Classical.choose_spec actualOldNativeUniformThresholdChoose432)
theorem actualOldNativeRawBorelUniformThresholdEq432:
    actualOldNativeRawBorelUniformRadius432=actualOldNativeUniformRho432 ∧
    actualOldNativeRawBorelUniformThreshold432=actualOldNativeUniformDeltaF432:=⟨rfl,rfl⟩
theorem actualOldNativeRawBorelUniformThresholdSpec432:
    0<actualOldNativeRawBorelUniformRadius432 ∧ 0<actualOldNativeRawBorelUniformThreshold432 ∧
      (∀ε:ℝ,0≤ε→ε≤actualOldNativeRawBorelUniformThreshold432→3*ε<1∧
        ε<actualOldNativeRawBorelUniformRadius432∧
        actualOldNativeUniformLogBound432 ε<actualOldNativeRawBorelUniformRadius432∧
        actualOldNativeUniformLogBound432 ε<Real.pi)∧
      (∀(I:Type)[Fintype I][Nonempty I][DecidableEq I]
      (A:ActualOldBasedMatrixBank432 I)(z:FrameVec I),
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<actualOldNativeRawBorelUniformRadius432→
      ‖z‖<actualOldNativeRawBorelUniformRadius432→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2):=
  actualOldNativeUniformThresholdSpec432
/-- One before-stage literal δF supplies BOTH original caller
inequalities, while the numerical stationary scalar event uses
the same δF parameter. -/
theorem actualOldNativeChooseCommonFrameThreshold432:
    let δF:=actualOldNativeUniformDeltaF432
    0<δF ∧ δF≤actualOldNativeUniformDeltaF432 ∧ δF≤actualOldNativeRawBorelUniformThreshold432:=
  ⟨actualOldNativeUniformThresholdSpec432.2.1,le_rfl,le_rfl⟩
#print axioms actualOldNativeRawBorelUniformThresholdSpec432
#print axioms actualOldNativeChooseCommonFrameThreshold432
end
end Step17Source.Occupied.Marked
