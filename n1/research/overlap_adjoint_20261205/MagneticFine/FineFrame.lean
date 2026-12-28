import FineFlux
import XuGap.ActualU1PolaritySpectralU01

/-!
# The literal periodic shifts and Wilson frame on magnetic links
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6000

open Matrix Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op SU2 Mat2 advance fundamental plaquette
  adjColor collar plaquetteWeight gammaSpin gradingSpin chir liftSpin polarity slack charge)
open XuGap.ActualU1GaugeAdmissionU01 (plaquetteGroup plaquette_group_matrix collar_chord_lt)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL
  adjoint_unitaryR)
open scoped Matrix.L2OpNorm
variable {n : ℕ} [NeZero n] {β : ℝ} {A : Config n}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1MatrixSpectralU01 XuGap.ActualU1PolaritySpectralU01
def periodicFiber (A : Config n) (i : Fin 4) (x : Site n) :=
  fiberColor (adMatrix (A (x,i)))

theorem periodic_block (A : Config n) (i : Fin 4) :
    fineShift A 1 i = blockShift (advancePerm i) (periodicFiber A i) := by
  ext k j
  by_cases h : j.1 = advance k.1 i <;> by_cases t : k.2.1 = j.2.1 <;>
    simp [fineShift,blockShift,advancePerm,periodicFiber,fiberColor,adMatrix,kronecker,
      kroneckerMap,Matrix.one_apply,h,t]

theorem periodic_spin (M : SpinM) (A : Config n) (i : Fin 4) :
    Commute (liftSpin M) (fineShift A 1 i) := by
  unfold Commute SemiconjBy
  rw [liftSpin_block,periodic_block,blockShift_mul,blockShift_mul]
  simp only [Equiv.refl_trans,Equiv.trans_refl,Equiv.refl_apply,periodicFiber,fiber_spin_color_commute]

def magneticFrame (A : Config n) : WilsonFrame (Slot n) where
  T := fineShift A 1
  gamma i := liftSpin (gammaSpin i)
  chir := XuGap.ActualFiniteSU2OverlapU01.chir
  shiftL i := by
    rw [periodic_block]
    exact blockShift_unitaryL _ _ fun x => by
      rw [periodicFiber,fiberColor_star,fiberColor_mul,adjoint_unitaryL,fiberColor_one]
  shiftR i := by
    rw [periodic_block]
    exact blockShift_unitaryR _ _ fun x => by
      rw [periodicFiber,fiberColor_star,fiberColor_mul,adjoint_unitaryR,fiberColor_one]
  gammaSA i := (actualWilsonFrame A).gammaSA i
  gammaSq i := (actualWilsonFrame A).gammaSq i
  cliff i j h := (actualWilsonFrame A).cliff i j h
  spins i j := periodic_spin (gammaSpin i) A j
  chirSA := (actualWilsonFrame A).chirSA
  chirSq := (actualWilsonFrame A).chirSq
  graded i := (actualWilsonFrame A).graded i
  signs i := periodic_spin gradingSpin A i

theorem magnetic_literal (A : Config n) :
    (magneticFrame A).H = fineKernel A 1 := rfl

theorem magnetic_hermitian (A : Config n) :
    (fineKernel A 1).IsHermitian := (magneticFrame A).H_star

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.periodic_block
#print axioms XuGap.MagneticGrid.periodic_spin
#print axioms XuGap.MagneticGrid.magnetic_literal
#print axioms XuGap.MagneticGrid.magnetic_hermitian
