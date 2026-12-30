import SelectedSector.Normalize
import SelectedSector.Special
import XuGap.SiteDescent

/-! All external field labels of the signed tests are determined
before the central resolution. Both descend with the original
phase and the physical current normalization. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J : Current Q bar s)

def Current.form (w : Momentum) : WeylPair →ₗ[ℂ] W :=
  spinColumn fun i => (-1/(2*J.cX)) • (descentPhase • bar i
    (∑ j, (w j : ℂ) • pauliRead j (fun k => J.J k.1 k.2)))

def Current.ray (u : WeylPair) : W :=
  (-1/(2*J.cX)) • onRay (spinColumn fun i => spinColumn fun j => spinColumn fun k =>
    descentPhase • bar j (J.J i k)) u

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {L : Type} [Group L] [TopologicalSpace L]
    {Z : ContinuumSector S L (Bool × W)} {J} (N : Laws J Z.fields)

theorem Laws.cX : (N.fields Z).cX = J.cX := rfl

theorem Laws.pauli (j : Fin 4) (v : SpinSlot → N.Space Z) :
    N.equiv Z (pauliRead j v) = pauliRead j (fun k => N.equiv Z (v k)) :=
  pauliRead_map (N.equiv Z).toLinearMap j v

theorem Laws.form (w : Momentum) (u : WeylPair) :
    N.equiv Z ((N.fields Z).oneForm w u) = J.form w u := by
  simp only [PointMultiplet.oneForm,Current.form,spinColumn,spinEval,LinearMap.coe_mk,
    AddHom.coe_mk,map_add,map_smul,N.bar_read,map_sum,N.pauli,N.J_read,N.cX]
  simp only [Finset.smul_sum,smul_comm descentPhase]

theorem Laws.ray (u : WeylPair) :
    N.equiv Z ((N.fields Z).rayCurrent u) = J.ray u := by
  simp only [PointMultiplet.rayCurrent,Current.ray,onRay,HookFrame.currentForm,
    PointMultiplet.rightHook,spinColumn,spinEval,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,N.bar_read,N.J_read,N.cX]

#print axioms XuGap.SelectedSector.Current.form
#print axioms XuGap.SelectedSector.Current.ray
#print axioms XuGap.SelectedSector.Laws.cX
#print axioms XuGap.SelectedSector.Laws.pauli
#print axioms XuGap.SelectedSector.Laws.form
#print axioms XuGap.SelectedSector.Laws.ray
end XuGap.SelectedSector
