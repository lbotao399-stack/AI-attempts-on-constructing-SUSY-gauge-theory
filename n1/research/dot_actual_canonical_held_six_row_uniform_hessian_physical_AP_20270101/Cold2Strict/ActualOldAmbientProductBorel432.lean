import ActualOldFrameAmbientVelocitySmooth432
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Borel product for literal ambient actual physical coordinates:
forward and reverse matrix entries and the finite real input and
frame arrays. No change of topology or measurable physical law. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I]
local notation "X" => Link n→Fin 2→Fin 2→ℂ
local notation "A" => ActualFrameInput n
local notation "Z" => FrameVec I
local notation "F" => ActualOldFrameAmbient432 n

theorem actualOldAmbientProductBorel432:
    BorelSpace (F×(A×Z)):=by
  have hX:BorelSpace X:=Pi.borelSpace
  have hA:BorelSpace A:=Pi.borelSpace
  have hZ:BorelSpace Z:=Pi.borelSpace
  have hF:BorelSpace F:=by
    change BorelSpace (X×X)
    exact @Prod.borelSpace X X _ _ hX _ _ hX (secondCountableTopologyEither_of_left X X)
  have hAZ:BorelSpace (A×Z):=
    @Prod.borelSpace A Z _ _ hA _ _ hZ (secondCountableTopologyEither_of_left A Z)
  exact @Prod.borelSpace F (A×Z) _ _ hF _ _ hAZ (secondCountableTopologyEither_of_right F (A×Z))

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientProductBorel432
