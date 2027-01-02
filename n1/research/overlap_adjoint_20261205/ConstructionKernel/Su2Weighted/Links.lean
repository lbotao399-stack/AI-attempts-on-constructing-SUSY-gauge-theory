import Su2Weighted.TracePolar

/-! Independent complex adjoint transport entries. The reverse is holomorphic transpose and equals the true inverse on the complex orthogonal locus. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

abbrev Links (n : ℕ) := Link n → ColorM

def actual (U : Config n) : Links n := fun e => adMatrix (U e)

theorem true_reverse (Z : Links n) (e : Link n) (h : (Z e)ᵀ * Z e = 1) :
    (Z e)ᵀ = (Z e)⁻¹ :=
  (Matrix.inv_eq_left_inv h).symm

theorem actual_reverse (U : Config n) (e : Link n) :
    (actual U e)ᵀ * actual U e = 1 := by
  have h : (actual U e)ᵀ = star (adMatrix (U e)) := by
    ext i j
    simp [actual,adMatrix,Matrix.star_apply,Complex.star_def]
  rw [h]
  exact adjoint_unitaryL _

theorem link_norm (U : Config n) (e : Link n) : ‖actual U e‖ = 1 :=
  ActualU1MatrixSpectralU01.unitary_norm _ (adjoint_unitaryL _)

theorem link_distance (Z W : Links n) (e : Link n) : ‖Z e - W e‖ ≤ ‖Z-W‖ :=
  norm_le_pi_norm (Z-W) e

theorem link_small (U : Config n) {Z : Links n} (hz : ‖Z - actual U‖ ≤ 1) (e : Link n) :
    ‖Z e‖ ≤ 2 := by
  linarith [add_norm (Z e) (actual U e),link_distance Z (actual U) e,link_norm U e]

variable [NeZero n]

def hopLink (Z : Links n) (μ : Fin 4) : Op n :=
  blockShift (advancePerm μ) (fun x => spinSeam x μ • fiberColor (Z (x,μ)))

def wilson (Z : Links n) : Op n := kernel (hopLink Z) (fun μ => (hopLink Z μ)ᵀ)

theorem hop_actual (U : Config n) (μ : Fin 4) : hopLink (actual U) μ = shift U μ :=
  (shift_block U μ).symm

theorem hop_transpose (U : Config n) (μ : Fin 4) : (shift U μ)ᵀ = star (shift U μ) := by
  ext i j
  rw [Matrix.transpose_apply,Matrix.star_apply]
  simp [shift,spinSeam,Complex.star_def,apply_ite]
  split_ifs <;> simp_all

theorem wilson_actual (U : Config n) : wilson (actual U) = wilsonH U := by
  simp only [wilson,show hopLink (actual U) = shift U from funext (hop_actual U),
    hop_transpose,kernel_actual]

theorem hop_delta (Z W : Links n) (μ : Fin 4) : ‖hopLink Z μ - hopLink W μ‖ ≤ ‖Z-W‖ := by
  rw [hopLink,hopLink,blockShift_sub]
  apply blockShift_norm_le _ _ _ (norm_nonneg _)
  intro x
  rw [← smul_sub,← fiberColor_sub,norm_smul,
    show ‖spinSeam x μ‖ = 1 by unfold spinSeam; split <;> simp, one_mul]
  exact (fiberColor_norm_le _).trans (link_distance Z W _)

end XuGap.Su2Construction.Weighted
end
