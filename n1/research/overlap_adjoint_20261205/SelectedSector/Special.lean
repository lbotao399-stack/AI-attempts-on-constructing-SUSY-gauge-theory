import SelectedSector.ScalarField
import XuGap.NativeOriginalB7PrimitiveCompatibility947

/-! The exceptional tensor of the measured packet is exactly the
lift of the one original quartic orbit, including the conjugation
in its undotted parametrization. -/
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

def Orbit.special : SpecialTensor (O.lorentz N) where
  table := O.lift N
  anchor := by
    have e := (O.multiplet N).base
    rw [nativeOriginal_dottedQuartic_monomial,spinUnit_real] at e
    exact e
  even := (O.multiplet N).tensor_even
  rotate g d := by
    have e := (O.multiplet N).quartic g (conj d)
    simp only [nativeOriginal_dottedQuartic_monomial,starRingEnd_self_apply,
      ←dottedMap_conj] at e
    exact e

theorem Orbit.same_action :
    nativeOriginalOldSpinMultiplet (O.special N) (O.multiplet N).current_even =
      O.multiplet N := rfl

#print axioms XuGap.SelectedSector.Orbit.special
#print axioms XuGap.SelectedSector.Orbit.same_action
end XuGap.SelectedSector
