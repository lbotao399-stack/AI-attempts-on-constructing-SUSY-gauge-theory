import SeaIsotropy.Domination

/-! A fixed family of possibly dependent rows, with coefficients selected after observing a projection. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
variable {ι : Type*} (I : Finset ι)
variable {n : ℕ} [NeZero n] (F : ι → Row n) (a : ι → ℂ)

def synthesis := ∑ i ∈ I, a i • F i

omit [NeZero n] in
theorem dual_sum :
    dual (synthesis I F a) = ∑ i ∈ I, star (a i) • dual (F i) := by
  unfold synthesis
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,SeaRows.dual,star_zero]
    rfl
  | @insert i I h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,← ih]
    ext j
    change star (a i * F i j + _) = star (a i) * star (F i j) + star _
    rw [star_add,star_mul,mul_comm]

omit [NeZero n] in
theorem contraction (v : ι → Vec n) (ha : ∑ i ∈ I, ‖a i‖^2 ≤ 1) :
    ‖∑ i ∈ I, star (a i) • v i‖^2 ≤ ∑ i ∈ I, ‖v i‖ ^ 2 := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simp only [norm_smul,norm_star]
  exact (Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖a i‖) (fun i => ‖v i‖)).trans
    (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha)

theorem speed_frame (ha : ∑ i ∈ I, ‖a i‖^2 ≤ 1) (U : Config n) (t c : ℝ) :
    speed U t (dual (synthesis I F a)) c ^ 2 ≤ ∑ i ∈ I, speed U t (dual (F i)) c ^ 2 := by
  simp only [SeaLocal.speed,dual_sum,map_sum,map_smul]
  exact contraction I a _ ha

#print axioms XuGap.SeaIsotropy.synthesis
#print axioms XuGap.SeaIsotropy.dual_sum
#print axioms XuGap.SeaIsotropy.contraction
#print axioms XuGap.SeaIsotropy.speed_frame

end XuGap.SeaIsotropy
