import SelectedSector.Orbit
import XuGap.ActualTaggedCommonEquivWard
import XuGap.PointParity

/-! Transport to the actual faithful quotient. Both charge columns
retain the original descent phase. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2000000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable (N : Laws J Z.fields) (O : Orbit J M B)

omit [MeasurableSpace L] in
theorem Laws.charge_read (i : Fin 2) (v : N.Space Z) :
    N.equiv Z ((N.fields Z).Q i v) = descentPhase • Q i (N.equiv Z v) :=
  actualTaggedCommonEquiv_Q Z N.tags.K N.anchors N.tags.R N.tags.read N.tags.parity
    J.π N.faithful.total N.faithful.proj N.faithful.detect Q N.tags.hq i v

omit [MeasurableSpace L] in
theorem Laws.bar_read (i : Fin 2) (v : N.Space Z) :
    N.equiv Z ((N.fields Z).bar i v) = descentPhase • bar i (N.equiv Z v) :=
  actualTaggedCommonEquiv_bar Z N.tags.K N.anchors N.tags.R N.tags.read N.tags.parity
    J.π N.faithful.total N.faithful.proj N.faithful.detect bar N.tags.hb i v

omit [MeasurableSpace L] in
theorem Laws.left_read (x : WeylPair) (v : N.Space Z) :
    N.equiv Z (spinEval x (N.fields Z).Q v) = descentPhase • spinEval x Q (N.equiv Z v) := by
  simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,N.charge_read]
  module

omit [MeasurableSpace L] in
theorem Laws.right_read (x : WeylPair) (v : N.Space Z) :
    N.equiv Z ((N.fields Z).rightHook.q x v) = descentPhase • spinEval x bar (N.equiv Z v) := by
  change N.equiv Z (spinEval x (N.fields Z).bar v) = _
  simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,N.bar_read]
  module

omit [MeasurableSpace L] in
theorem Laws.current_read (x : WeylPair × WeylPair) :
    N.equiv Z ((N.fields Z).axialState x) = J.axial x.1 x.2 := by
  change (N.equiv Z).toLinearMap ((N.fields Z).axialState x) = _
  rw [PointMultiplet.axialState_map]
  simp only [PointMultiplet.axialForm,Current.axial,LinearEquiv.coe_coe,N.J_read]

include O in
theorem Orbit.current_act (g : L) (x : WeylPair × WeylPair) :
    M.act N g ((N.fields Z).axialState x) = (N.fields Z).axialState (B.row g x) := by
  apply (N.equiv Z).injective
  rw [M.pushed,N.current_read,N.current_read]
  exact O.axial g _ _

include O in
theorem Orbit.left_act (g : L) (x : WeylPair) (v : N.Space Z) :
    M.act N g (spinEval x (N.fields Z).Q v) =
      spinEval (B.matrix g x) (N.fields Z).Q (M.act N g v) := by
  apply (N.equiv Z).injective
  rw [M.pushed,N.left_read,N.left_read,M.pushed,map_smul,M.left N B O.dotted]

include O in
theorem Orbit.right_act (g : L) (x : WeylPair) (v : N.Space Z) :
    M.act N g ((N.fields Z).rightHook.q x v) =
      (N.fields Z).rightHook.q (dottedMap (B.matrix g) x) (M.act N g v) := by
  apply (N.equiv Z).injective
  rw [M.pushed,N.right_read,N.right_read,M.pushed,map_smul,O.dotted g x]

include O in
def Orbit.lorentz : PointLorentz (N.chart Z) B where
  act := M.act N
  field := M.point N
  axial g u d := O.current_act N g (u,d)
  left := O.left_act N
  right := O.right_act N
  charge := SpinKinematics.spin_covariant (M.charge N B O.dotted)

def Orbit.parity : PointParity (O.lorentz N) where
  sign := M.act N M.z
  test := M.parity N
  label := N.label_parity Z
  rotate g v := by
    change M.act N g (M.act N M.z v) = M.act N M.z (M.act N g v)
    rw [←Module.End.mul_apply,←Module.End.mul_apply,←map_mul,←map_mul,M.central]

#print axioms XuGap.SelectedSector.Laws.charge_read
#print axioms XuGap.SelectedSector.Laws.bar_read
#print axioms XuGap.SelectedSector.Laws.left_read
#print axioms XuGap.SelectedSector.Laws.right_read
#print axioms XuGap.SelectedSector.Laws.current_read
#print axioms XuGap.SelectedSector.Orbit.current_act
#print axioms XuGap.SelectedSector.Orbit.left_act
#print axioms XuGap.SelectedSector.Orbit.right_act
#print axioms XuGap.SelectedSector.Orbit.lorentz
#print axioms XuGap.SelectedSector.Orbit.parity
end XuGap.SelectedSector
