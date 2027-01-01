import ActualOldNativeRawUniformRootedUnique432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator
noncomputable section
def actualOldNativeUniformRho432:ℝ:=Classical.choose actualOldNativeUniformThresholdChoose432
def actualOldNativeUniformDeltaF432:ℝ:=Classical.choose (Classical.choose_spec actualOldNativeUniformThresholdChoose432)
theorem actualOldNativeUniformThresholdSpec432:
    0<actualOldNativeUniformRho432∧0<actualOldNativeUniformDeltaF432∧
      (∀ε:ℝ,0≤ε→ε≤actualOldNativeUniformDeltaF432→3*ε<1∧ε<actualOldNativeUniformRho432∧
        actualOldNativeUniformLogBound432 ε<actualOldNativeUniformRho432∧
        actualOldNativeUniformLogBound432 ε<Real.pi)∧
      (∀(I:Type)[Fintype I][Nonempty I][DecidableEq I]
      (A:ActualOldBasedMatrixBank432 I)(z:FrameVec I),
      ‖A-actualOldBasedFlatBank432 (I:=I)‖<actualOldNativeUniformRho432→‖z‖<actualOldNativeUniformRho432→
      ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2):=
  Classical.choose_spec (Classical.choose_spec actualOldNativeUniformThresholdChoose432)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformThresholdSpec432
