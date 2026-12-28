import RayRead
import XuGap.AngularMotion

/-!
# Angular displacements on the same graded band tests

The remaining relation is the angular displacement of the separated
first descendant. It is different from the translation of the pair
itself, already proved on both orders. The transfer maps and the parity
of the second finite part are consequences of the physical data.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {z : Z} {R : RotationFields Y}
    {Ω A B : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {D : AngularExpansion Ω A B}
    {faith : band_separation C l}
    {N : AngularWord (band_tests C l faith) (B × Z)}

structure PhysicalMotion (faith : band_separation C l) (D : AngularExpansion Ω A B)
    (N : AngularWord (band_tests C l faith) (B × Z)) (z : Z) where
  U : AngularWord (band_tests C l faith) A
  M : AngularWord (band_tests C l faith) B
  even : ∀ b k, SingleParity F false (l (M.field b k))
  motion : ∀ b j, U.test (D.d b) j =ᶠ[atTop]
    N.test (b,z) (j.along J z) + M.test b (j.charge Z₀ (components (perp z)))

variable (a : FrameCharges F l R (components z) (components (perp z)))
    (G : PhysicalMotion faith D N z)

def PhysicalMotion.read (G : PhysicalMotion faith D N z)
    (a : FrameCharges F l R (components z) (components (perp z))) :
    AngularMotion D N z (R.along (components (bar z))) R.q where
  U := G.U
  M := G.M
  T := BandTest.along J z
  Q := BandTest.charge Z₀ (components (perp z))
  hp := a.move_along C
  hq := a.move_q C
  motion := G.motion

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

theorem PhysicalMotion.primitive_even (fp : FinitePart) (w : Ω) :
    SingleParity F false (l ((G.read a).primitive fp w)) := by
  intro t
  change F.smear t (!false) (l (G.M.part fp (D.lift w))) = 0
  have e (k) := G.even (D.lift w) k t
  simp only [AngularWord.part,map_sum,map_smul,e,smul_zero,Finset.sum_const_zero]

#print axioms XuGap.EnergyUnits.PhysicalMotion.primitive_even
end EnergyUnits
end XuGap
