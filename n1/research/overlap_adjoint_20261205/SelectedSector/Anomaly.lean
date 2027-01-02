import SelectedSector.ScalarField
import SelectedSector.Aligned

/-! The conjugate scalar on this same faithful chart is invariant
because its point form is the adjoint of the scalar point form.
Both anomaly labels therefore have their true scalar action. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2100000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable (N : Laws J Z.fields) (O : Orbit J M B)

theorem Orbit.fixed_of_forms (v : N.Space Z) (g : L)
    (h : (N.chart Z).contravariant g⁻¹ v v) : (O.lorentz N).act g v = v := by
  apply (N.chart Z).point_ext (O.parity N)
    (actualFaithfulChart_realTests Z N.tags.K N.anchors N.closure)
    (actualFaithfulChart_allTests Z N.tags.K N.anchors N.closure)
  intro x y
  rw [(O.lorentz N).field g⁻¹ _ x y,←Module.End.mul_apply,←map_mul,inv_mul_cancel,
    map_one,Module.End.one_apply,←h]

omit [MeasurableSpace L] in
theorem Laws.conjugate_point (u v : S.resolution.smooth) :
    (N.chart Z).point (N.atLabel Z false (J.M s)) u v =
      conj ((N.chart Z).point (N.phi Z) v u) := by
  rw [N.original]
  have e := Z.fields.adjoint (false,s) 0 u v
  rw [N.star] at e
  exact (actualFaithfulLabel_full_read Z N.tags.K N.anchors N.closure (false,J.M s) 0 u v).trans e

theorem Orbit.star_fixed (g : L) :
    (O.lorentz N).act g (N.atLabel Z false (J.M s)) = N.atLabel Z false (J.M s) := by
  apply O.fixed_of_forms N
  intro x y
  rw [N.conjugate_point,N.conjugate_point,(O.scalarField N).invariant g⁻¹ y x]

omit [MeasurableSpace L] in
theorem Laws.anomaly : (N.fields Z).X = J.cX • N.phi Z + J.c₀ • N.unit Z := by
  apply (N.equiv Z).injective
  change N.equiv Z (N.atLabel Z false (J.cX • s + J.c₀ • J.one)) = _
  rw [N.at_read,map_add,map_smul,map_smul,map_add,map_smul,map_smul,N.phi_read,
    N.unit_read,J.evenS]

omit [MeasurableSpace L] in
theorem Laws.anomaly_star : (N.fields Z).Xstar =
    conj J.cX • N.atLabel Z false (J.M s) + conj J.c₀ • N.unit Z := by
  apply (N.equiv Z).injective
  change N.equiv Z (N.atLabel Z false (conj J.cX • J.M s + conj J.c₀ • J.one)) = _
  rw [N.at_read,map_add,map_smul,map_smul,map_add,map_smul,map_smul,N.at_read,N.unit_read]

theorem Orbit.X (g : L) : (O.lorentz N).act g (N.fields Z).X = (N.fields Z).X := by
  rw [N.anomaly,map_add,map_smul,map_smul,O.unit_fixed]
  exact congrArg (fun x => J.cX • x + J.c₀ • N.unit Z) (O.invariant N g)

theorem Orbit.Xstar (g : L) : (O.lorentz N).act g (N.fields Z).Xstar = (N.fields Z).Xstar := by
  rw [N.anomaly_star,map_add,map_smul,map_smul,O.unit_fixed,O.star_fixed]

#print axioms XuGap.SelectedSector.Orbit.fixed_of_forms
#print axioms XuGap.SelectedSector.Laws.conjugate_point
#print axioms XuGap.SelectedSector.Orbit.star_fixed
#print axioms XuGap.SelectedSector.Laws.anomaly
#print axioms XuGap.SelectedSector.Laws.anomaly_star
#print axioms XuGap.SelectedSector.Orbit.X
#print axioms XuGap.SelectedSector.Orbit.Xstar
end XuGap.SelectedSector
