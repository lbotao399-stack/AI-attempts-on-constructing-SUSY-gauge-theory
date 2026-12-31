import SeaChiral.Result

/-! The real cross term keeps the phase on each endpoint row. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : ι → Ω → Row r.geometry.n) (z : ι → ℝ)
variable {f h : Ω → Row r.geometry.n} {t y : ℝ}
def cluster (w : Ω) : Row r.geometry.n :=
  synthesis I (fun i => F i w) (fun i => (z i : ℂ))

def gram (t : ℝ) (f h : Ω → Row r.geometry.n) (w : Ω) : ℝ :=
  density r t (U w) * (⟪act (star (center (U w) t)) (dual (f w)),
    act (star (center (U w) t)) (dual (h w))⟫_ℂ).re

omit [MeasurableSpace Ω] in
theorem gram_self (t : ℝ) (f : Ω → Row r.geometry.n) :
    gram r U t f f = SeaChiral.cost r U t f := by
  funext w
  simp [gram,SeaChiral.cost,energy,work,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

omit [MeasurableSpace Ω] in
theorem gram_upper (ht : 0 < t) (hu : t ≤ 1) (w : Ω) :
    gram r U t f h w ≤ (SeaChiral.cost r U t f w + SeaChiral.cost r U t h w) / 2 := by
  unfold gram SeaChiral.cost energy work
  rw [← mul_add, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (density_nn r _ ht hu)
  apply (Complex.re_le_norm _).trans
  refine (norm_inner_le_norm _ _).trans ?_
  have q := sq_nonneg (‖act (star (center (U w) t)) (dual (f w))‖ -
    ‖act (star (center (U w) t)) (dual (h w))‖)
  linarith only [q]

omit [MeasurableSpace Ω] in
theorem quadratic (t : ℝ) (w : Ω) :
    SeaChiral.cost r U t (cluster r I F z) w =
      ∑ i ∈ I, ∑ j ∈ I, (z i * z j) * gram r U t (F i) (F j) w := by
  rw [← gram_self]
  simp only [gram,cluster,dual_sum,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,Complex.star_def,Complex.conj_ofReal,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

#print axioms XuGap.SeaMeasured.cluster
#print axioms XuGap.SeaMeasured.gram
#print axioms XuGap.SeaMeasured.gram_self
#print axioms XuGap.SeaMeasured.gram_upper
#print axioms XuGap.SeaMeasured.quadratic

end XuGap.SeaMeasured
