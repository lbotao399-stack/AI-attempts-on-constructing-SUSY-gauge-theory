import SelectedSector.DescentDirections
import XuGap.OrientedFields

/-! The last signed direction is the exact physical primitive,
evaluated on the same spin register as the calibrated stress. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2100000

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J : Current Q bar s)

def Current.velocity (u z : WeylPair) (b : W) (w : Momentum) : W :=
  ∑ j, (w j:ℂ) • pauliRead j (fun x =>
    spinEval u (J.slotB (conj u) z b x.1 (spinUnit x.2)))

def Current.primitive (A : SpinSlots 1 5 →ₗ[ℂ] W) (u : WeylPair) (x : Spatial) :=
  J.velocity u (oppositeColumn u) (A (dottedMonomial 4 (conj u))) (spaceVector x)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {L : Type} [Group L] [TopologicalSpace L]
    {Z : ContinuumSector S L (Bool × W)} {J} (N : Laws J Z.fields)

theorem Laws.velocity (u z : WeylPair) (b : N.Space Z) (w : Momentum) :
    N.equiv Z ((N.fields Z).velocityB u z b w) =
      J.velocity u z (N.equiv Z b) w := by
  simp only [PointMultiplet.velocityB,PointMultiplet.columnB,Current.velocity,
    spinEval,map_sum,map_smul,N.pauli,map_add,N.slotB]

variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
    (O : Orbit J M B)

theorem Orbit.primitive_read (u : WeylPair) (x : Spatial) :
    N.equiv Z ((O.special N).primitive u x) = J.primitive O.R u x := by
  rw [SpecialTensor.primitive,N.velocity]
  exact congrArg (fun b => J.velocity u (oppositeColumn u) b (spaceVector x))
    (O.lift_read N (dottedMonomial 4 (conj u)))

#print axioms XuGap.SelectedSector.Current.velocity
#print axioms XuGap.SelectedSector.Current.primitive
#print axioms XuGap.SelectedSector.Laws.velocity
#print axioms XuGap.SelectedSector.Orbit.primitive_read
end XuGap.SelectedSector
