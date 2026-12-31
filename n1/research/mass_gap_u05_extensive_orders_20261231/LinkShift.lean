import LinkVolume.Series
import XuGap.ActualU1AdjointChordU01

/-! The adjoint shift changes by at most three times the largest fundamental chord, uniformly in the lattice size. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01

def near (U : Config n) (δ : ℝ) : Prop := ∀ e, ‖1-fundamental (U e)‖ ≤ δ

omit [NeZero n] in
theorem seam_size (x : Site n) (μ : Fin 4) : ‖spinSeam x μ‖ = 1 := by
  unfold spinSeam
  split <;> simp

theorem shift_dist (d : 0 ≤ δ) (e : near U δ) (μ : Fin 4) :
    ‖shift U μ - shift (identityConfig n) μ‖ ≤ 3*δ := by
  rw [shift_block,shift_block,blockShift_sub]
  refine blockShift_norm_le _ _ _ (by positivity) ?_
  intro x
  simp only [shiftFiber,identityConfig,adjoint_one,← smul_sub,← fiberColor_sub,
    norm_smul,seam_size,one_mul]
  apply (fiberColor_norm_le _).trans
  exact (adjoint_chord_le _).trans (mul_le_mul_of_nonneg_left (e _) (by norm_num))

theorem chir_size : ‖chir (n:=n)‖ = 1 :=
  XuGap.ActualU1MatrixSpectralU01.unitary_norm _
    (by rw [actual_chir_star,actual_chir_sq])

theorem spin_size (μ : Fin 4) : ‖liftSpin (n:=n) (gammaSpin μ)‖ = 1 :=
  (flatFrame n).gamma_norm μ

#print axioms LinkVolume.near
#print axioms LinkVolume.seam_size
#print axioms LinkVolume.shift_dist
#print axioms LinkVolume.chir_size
#print axioms LinkVolume.spin_size

end LinkVolume
end
