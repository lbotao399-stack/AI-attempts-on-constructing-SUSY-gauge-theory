import SelectedSector.PrimitiveDirection
import SelectedSector.PullBasis
import XuGap.CollisionSpace

/-! All entries of the finite input window are checked on one
original list. Its charge, derivative and quartic entries are the
same after passage to any selected field space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2200000

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} (J : Current Q bar s)

def Current.collision (A : SpinSlots 1 5 →ₗ[ℂ] W) : CollisionLabel → W
  | .inl _ => s
  | .inr (.inl (i,j,k)) => descentPhase • bar i (J.J j k)
  | .inr (.inr (.inl (i,j,k,l))) => descentPhase • Q i (descentPhase • bar j (J.J k l))
  | .inr (.inr (.inr (.inl (i,j,k,l)))) => actualCommonClassDeriv Q bar i j (J.J k l)
  | .inr (.inr (.inr (.inr i))) => A (Pi.basisFun ℂ _ i)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {L : Type} [Group L] [TopologicalSpace L]
    {Z : ContinuumSector S L (Bool × W)} {J} (N : Laws J Z.fields)
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
    (O : Orbit J M B)

theorem Orbit.collision (i : CollisionLabel) :
    N.equiv Z ((O.special N).collisionLabel (N.phi Z) i) = J.collision O.R i := by
  rcases i with _ | ⟨i,j,k⟩ | ⟨i,j,k,l⟩ | ⟨i,j,k,l⟩ | i
  · exact N.phi_read Z
  · rw [SpecialTensor.collisionLabel,N.bar_read,N.J_read]; rfl
  · rw [SpecialTensor.collisionLabel,N.charge_read,N.bar_read,N.J_read]; rfl
  · rw [SpecialTensor.collisionLabel,N.derivative_read,N.J_read]; rfl
  · exact O.lift_read N _

theorem Orbit.window {m : ℕ} {tb : TensorBasis W} (w : TensorWindow tb m)
    (h : ∀ i, J.collision O.R i ∈ LinearMap.range w.restore) :
    CollisionSpace (O.special N) (N.phi Z)
      (LinearMap.range (pullWindow (N.equiv Z) w).restore) := by
  intro i
  obtain ⟨v,hv⟩ := h i
  exact ⟨v,(N.equiv Z).injective ((pullWindow.restore _ w v).trans
    (hv.trans (O.collision N i).symm))⟩

#print axioms XuGap.SelectedSector.Current.collision
#print axioms XuGap.SelectedSector.Orbit.collision
#print axioms XuGap.SelectedSector.Orbit.window
end XuGap.SelectedSector
