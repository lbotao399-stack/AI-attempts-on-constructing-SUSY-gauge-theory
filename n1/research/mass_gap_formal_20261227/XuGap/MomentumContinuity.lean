import XuGap.ActionContinuity
import XuGap.AxialTransform

/-!
# Borel momentum covariance implies continuity in the symmetry parameter
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}

variable [MeasurableSpace Λ] [BorelSpace Λ] [IsTopologicalGroup Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    {A : LorentzAction J Λ} (B : SpinKinematics A)

include B in
omit [CompleteSpace H] [BorelSpace Λ] [IsTopologicalGroup Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ] in
theorem SpinKinematics.momentum_meas (p : FourMomentum) :
    Measurable fun g => A.momentum g p := by
  have m : Measurable fun g => A.onMomenta g (jointVector p) :=
    B.momMeas.comp (measurable_id.prodMk measurable_const)
  have a := splitPosition_continuous.measurable.comp m
  change Measurable fun g => splitPosition (jointVector
    (A.momentum g (splitPosition (jointVector p)))) at a
  simpa only [split_joint] using a

include B in
omit [CompleteSpace H] in
theorem SpinKinematics.momentum_cont : Continuous A.momentum := by
  exact continuous_pi fun p => measurable_action_continuous A.momentum
    (fun g => (A.motion g).continuous) B.momentum_meas A.unitMomentum A.productMomentum p

#print axioms XuGap.SpinKinematics.momentum_meas
#print axioms XuGap.SpinKinematics.momentum_cont

end XuGap
