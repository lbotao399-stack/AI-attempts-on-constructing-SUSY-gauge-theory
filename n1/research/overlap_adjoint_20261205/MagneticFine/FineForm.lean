import FineGap
import XuGap.OrderedReality

/-!
# A skew ordered Majorana matrix with the periodic magnetic Wilson sign
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op SU2 Mat2 advance fundamental plaquette
  adjColor collar plaquetteWeight gammaSpin gradingSpin chir liftSpin polarity slack charge spinJ orderedMatrix orderedWord pfaffianOrdered slotCount)
open XuGap.ActualU1GaugeAdmissionU01 (plaquetteGroup plaquette_group_matrix collar_chord_lt)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_mul adjoint_inverse adjoint_unitaryL
  adjoint_unitaryR)
open scoped Matrix.L2OpNorm
variable {n : ℕ} [NeZero n] {β : ℝ} {A : Config n}
open XuGap.OriginalMeasure
open XuGap.ActualU1PolarityConvergenceU01
variable (h : twistedGauge β A ≠ 0)
theorem magnetic_fixed_shift (A : Config n) (i : Fin 4) :
    (slotSwap n).fixed (fineShift A 1 i) := by
  intro j k
  simp only [fineShift,slotSwap,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
    spinSwap.flip.injective.eq_iff]
  split
  · next e => simp [e.2,spinSwap.square]
  · simp

theorem magnetic_fixed_kernel (A : Config n) :
    (slotSwap n).fixed (fineKernel A 1) := by
  let J := slotSwap n
  refine J.fixed_prod (fixed_lift _ XuGap.OriginalMeasure.real_grading) ?_
  refine J.fixed_sum (J.fixed_neg J.fixed_one) (J.fixed_finset _ _ ?_)
  intro i
  have b := magnetic_fixed_shift A i
  have c : conj (1/2:ℂ) = 1/2 := by simp [map_ofNat]
  exact J.fixed_sum (J.fixed_sub J.fixed_one (J.fixed_smul c (J.fixed_sum b (J.fixed_star b))))
    (J.fixed_prod (fixed_lift _ (real_gamma i)) (J.fixed_smul c (J.fixed_sub b (J.fixed_star b))))

include h in
theorem magnetic_fixed_sign :
    (slotSwap n).fixed (polarity (fineKernel (seam A) 1)) := by
  let J := slotSwap n
  have b := magnetic_fixed_kernel (seam A)
  have s := polarity_series_summable _ (fine_wilson_bounds h).1
  refine J.fixed_prod (J.fixed_smul (by simp [map_ofNat]) b) (J.fixed_series _ s ?_)
  intro k
  exact J.fixed_smul (by simp [map_ofNat]) (J.fixed_pow
    (J.fixed_sub J.fixed_one (J.fixed_smul (by simp [map_ofNat]) (J.fixed_pow b 2))) k)

def magneticOverlap (A : Config n) : Op n :=
  (1/2:ℂ) • (1 + chir * polarity (fineKernel (seam A) 1))

theorem magnetic_herm (A : Config n) :
    chir * magneticOverlap A = (1/2:ℂ) • (chir + polarity (fineKernel (seam A) 1)) := by
  rw [magneticOverlap,Algebra.mul_smul_comm,mul_add,mul_one,←mul_assoc,chir_sq,one_mul]

include h in
theorem magnetic_skew :
    Skew (orderedMatrix (charge * magneticOverlap A)) := by
  have b : star (chir * magneticOverlap A) = chir * magneticOverlap A := by
    rw [magnetic_herm,star_smul,star_add,chir_star,(magnetic_sign_laws h).2]
    norm_num
  have a : (slotSwap n).fixed (chir * magneticOverlap A) := by
    rw [magnetic_herm]
    exact (slotSwap n).fixed_smul (by simp [map_ofNat])
      ((slotSwap n).fixed_sum (fixed_lift _ XuGap.OriginalMeasure.real_grading) (magnetic_fixed_sign h))
  rw [charge_factor,mul_assoc]
  intro i j
  exact skew_form _ b a _ _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.magnetic_fixed_shift
#print axioms XuGap.MagneticGrid.magnetic_fixed_kernel
#print axioms XuGap.MagneticGrid.magnetic_fixed_sign
#print axioms XuGap.MagneticGrid.magnetic_herm
#print axioms XuGap.MagneticGrid.magnetic_skew
