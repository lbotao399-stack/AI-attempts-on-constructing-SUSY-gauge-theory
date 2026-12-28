import LocalBounds.PointBox
import LocalBounds.BoxPlateau

/-!
# Insertion of the spatial box on a single compressed word

We use the norm-continuous orbit on the exterior energy band. No
commutation assumption between the point field and the band is used.
-/
noncomputable section
open MeasureTheory Set Topology Filter Real
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap FourierTransform
namespace XuGap
open Compose
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4700

variable {L : Spatial →L[ℝ] Spacetime} {d : Fin 3 → ℝ}
open Continuum
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
local notation "OpH" => H →L[ℂ] H

def Compose.transferOrbit (m : Motion s) (e : ℝ) (U : OpH) (x : Momentum) : OpH :=
  (m.tr e).orbit U (coordinates ((-(2*π)) • x))

theorem Compose.transfer_cont (m : Motion s) (e : ℝ) (U : OpH) :
    Continuous (transferOrbit m e U) :=
  ((m.tr e).differentiable U).continuous.comp
    (coordinates.continuous.comp (continuous_const.smul continuous_id))

theorem Compose.operator_integral (m : Motion s) (e : ℝ) (f : CompactTransfer) (U : OpH) :
    operatorTest m e f U = ∫ x, inverseKernel f.test x • transferOrbit m e U x := by
  change offsetRead ((operatorOrbit m).raw e U) 0 f = _
  simp only [offsetRead,add_zero]
  rfl

theorem Compose.shifted_integral (m : Motion s) (e : ℝ) (L : Spatial →L[ℝ] Spacetime)
    (f : CompactTransfer) (U : OpH) (y : Spatial) :
    operatorTest m e f (spatialWord m e L U y) =
      ∫ x, inverseKernel f.test (x-testShift L y) • transferOrbit m e U x := by
  rw [operator_integral,← integral_add_right_eq_self (fun x =>
    inverseKernel f.test (x-testShift L y) • transferOrbit m e U x) (testShift L y)]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_cancel_right]
  simp only [transferOrbit,spatialWord,smul_add,map_add,test_shift,Translations.orbit,
    (m.tr e).mulL,(m.tr e).mulR,mul_assoc]

theorem Compose.shift_product_integrable (L : Spatial →L[ℝ] Spacetime)
    (hd : ∀ i, 0 < d i) (p : Spatial) (f : CompactTransfer) :
    Integrable (fun z : Spatial × Momentum => ‖boxKernel spatialKernel d p z.1‖ *
      ‖inverseKernel f.test (z.2-testShift L z.1)‖) (volume.prod volume) := by
  let K := boxKernel spatialKernel d p
  let Q (y : Spatial) (x : Momentum) := ‖K y‖ * ‖inverseKernel f.test (x-testShift L y)‖
  have norm (x y) : ‖Q y x‖ = Q y x := Real.norm_of_nonneg (by unfold Q; positivity)
  have each (y) : (∫ x, Q y x) = ‖K y‖ * kernelNorm f := by
    unfold Q kernelNorm
    rw [integral_const_mul]
    exact congrArg (fun a => ‖K y‖ * a)
      (integral_sub_right_eq_self (fun x => ‖inverseKernel f.test x‖) (testShift L y))
  have cont : Continuous (Function.uncurry Q) := by
    have ck : Continuous K := boxKernel_cont _ _ _
    unfold Function.uncurry Q
    fun_prop
  change Integrable (Function.uncurry Q) (volume.prod volume)
  rw [integrable_prod_iff cont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun y => ?_),?_⟩
  · have hx : Integrable (fun z => ‖inverseKernel f.test z‖) volume :=
      (inverseKernel f.test).integrable.norm
    exact (hx.comp_sub_right (testShift L y)).const_mul ‖K y‖
  · simp only [Function.uncurry_apply_pair,norm,each]
    exact (boxKernel_integrable spatialKernel hd p).1.norm.mul_const _

theorem Compose.insert_box (m : Motion s) (e : ℝ) (U : OpH)
    (hd : ∀ i, 0 < d i) {p : Spatial} {f : CompactTransfer}
    (cover : boxCovers L d p f) :
    operatorTest m e f (boxRead m e L U spatialKernel d p) = operatorTest m e f U := by
  let K := boxKernel spatialKernel d p
  let Q (y : Spatial) (x : Momentum) :=
    (K y * inverseKernel f.test (x-testShift L y)) • transferOrbit m e U x
  have hc : Continuous (Function.uncurry Q) := by
    have ck : Continuous K := boxKernel_cont _ _ _
    have ct := transfer_cont m e U
    unfold Function.uncurry Q
    fun_prop
  have hi : Integrable (Function.uncurry Q) (volume.prod volume) := by
    refine ((shift_product_integrable L hd p f).mul_const ‖U‖).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖(K z.1 * inverseKernel f.test (z.2-testShift L z.1)) • transferOrbit m e U z.2‖ ≤
      ‖K z.1‖ * ‖inverseKernel f.test (z.2-testShift L z.1)‖ * ‖U‖
    rw [norm_smul,norm_mul]
    exact mul_le_mul_of_nonneg_left ((m.tr e).bound U _) (by positivity)
  have hsp := spatial_smear_integrable (boxKernel_integrable spatialKernel hd p).1
    (spatial_word_cont m e L U) (fun y => (m.tr e).bound U (L y))
  have heq (y) : operatorTest m e f (boxKernel spatialKernel d p y • spatialWord m e L U y) =
      ∫ x, Q y x := by
    rw [map_smul,shifted_integral,← integral_smul]
    simp only [Q,K,smul_smul]
  rw [boxRead,← (operatorTest m e f).integral_comp_comm hsp]
  simp_rw [heq]
  rw [integral_integral_swap hi,operator_integral]
  apply integral_congr_ae
  filter_upwards with x
  unfold Q K
  rw [integral_smul_const,covered_inverse hd cover]

theorem Compose.operator_kernel_bound (m : Motion s) (e : ℝ) (f : CompactTransfer) (U : OpH) :
    ‖operatorTest m e f U‖ ≤ kernelNorm f * ‖U‖ := by
  rw [operator_integral]
  have hi : Integrable (fun x => ‖inverseKernel f.test x‖ * ‖U‖) volume :=
    (inverseKernel f.test).integrable.norm.mul_const ‖U‖
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq (integral_mul_const _ _)
  filter_upwards with x
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((m.tr e).bound U _) (norm_nonneg _)

theorem Compose.covered_test (m : Motion s) (e : ℝ) (U : OpH)
    (hd : ∀ i, 0 < d i) {p : Spatial} {f : CompactTransfer}
    (cover : boxCovers L d p f) :
    ‖operatorTest m e f U‖ ≤ kernelNorm f * ‖boxRead m e L U spatialKernel d p‖ := by
  exact (congrArg norm (insert_box m e U hd cover).symm).trans_le (operator_kernel_bound _ _ _ _)

#print axioms XuGap.Compose.transfer_cont
#print axioms XuGap.Compose.operator_integral
#print axioms XuGap.Compose.shifted_integral
#print axioms XuGap.Compose.shift_product_integrable
#print axioms XuGap.Compose.insert_box
#print axioms XuGap.Compose.operator_kernel_bound
#print axioms XuGap.Compose.covered_test
end XuGap
