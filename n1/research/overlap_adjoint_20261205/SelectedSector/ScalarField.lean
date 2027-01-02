import SelectedSector.Statistics
import XuGap.ActualFaithfulChartReality
import XuGap.ActualFaithfulChartAllTests
import XuGap.ScalarSource
import XuGap.ScalarFrame

/-! The Wilson identity uses the actual unit and the scalar in
the original FZ multiplet. Both lift without an orbit assumption
on the unit label. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2300000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable (N : Laws J Z.fields) (O : Orbit J M B)

include O in
theorem Orbit.scalarField : ScalarSource (N.chart Z) (N.phi Z) (N.unit Z) where
  scalar := N.parity false _ (N.pointScalar Z).even
  identity := N.parity false _ (N.identity Z).even
  smears := (N.pointScalar Z).scalar
  constant := (N.identity Z).trivial
  unit := (N.chart Z).unit_entry (N.identity Z) (N.mass Z)
  invariant := by
    intro g
    have h := (O.multiplet N).point g (N.phi Z)
    rwa [O.invariant] at h

theorem Orbit.unit_fixed (g : L) : (O.lorentz N).act g (N.unit Z) = N.unit Z := by
  apply (N.chart Z).point_ext (O.parity N)
    (actualFaithfulChart_realTests Z N.tags.K N.anchors N.closure)
    (actualFaithfulChart_allTests Z N.tags.K N.anchors N.closure)
  intro x y
  rw [(O.lorentz N).field g⁻¹ _ x y,←Module.End.mul_apply,←map_mul,inv_mul_cancel,
    map_one,Module.End.one_apply,(O.scalarField N).unit,(O.scalarField N).unit]
  exact (Z.action.motion g⁻¹).W.inner_map_map _ _

omit [MeasurableSpace L] in
theorem Laws.point_mean : (N.chart Z).mean (N.phi Z) = point Z.fields (false,s) :=
  N.original Z _ _

#print axioms XuGap.SelectedSector.Orbit.scalarField
#print axioms XuGap.SelectedSector.Orbit.unit_fixed
#print axioms XuGap.SelectedSector.Laws.point_mean
end XuGap.SelectedSector
