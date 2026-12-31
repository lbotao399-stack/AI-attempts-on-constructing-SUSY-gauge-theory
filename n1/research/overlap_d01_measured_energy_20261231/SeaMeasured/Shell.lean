import SeaMeasured.Gram

/-! The two odd directions cost a fifth power, with one further mass spent at the extraction scale. -/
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
variable {a R L J P T : ℝ}
def shell (a R L J : ℝ) (j : ℕ) :=
  (R * (a*L^j)) * a^5 * J^j / (a*L^j)^4

theorem shell_identity (ha : 0 < a) (hl : 2 ≤ L) (j : ℕ) :
    shell a R L J j = (a^2*R) * (J / L^3)^j := by
  have h : 0 < L := by linarith
  rw [shell,div_pow,pow_right_comm L 3 j]
  field_simp
  ring

theorem decay (hl : 2 ≤ L) (hj : J ^ 5 ≤ L ^ 6) :
    J / L^3 ≤ 1 / L ∧ 1/L ≤ 1/2 := by
  have l : 1 ≤ L := by linarith
  have p : 0 < L := by linarith
  have d : J ≤ L^2 := by
    apply le_of_pow_le_pow_left₀ (show 5 ≠ (0:ℕ) by decide) (by positivity)
    rw [← pow_mul]
    exact hj.trans (pow_le_pow_right₀ l (by norm_num))
  constructor
  · rw [div_le_div_iff₀ (by positivity) p]
    simpa [pow_succ] using mul_le_mul_of_nonneg_right d p.le
  · exact one_div_le_one_div_of_le (by norm_num) hl

theorem shell_sum (ha : 0 < a) (hr : 0 ≤ R) (hl : 2 ≤ L) (hj : 0 ≤ J)
    (hd : J^5 ≤ L^6) (n : ℕ) :
    ∑ j ∈ Finset.range n, shell a R L J j ≤ 2 * a^2 * R := by
  have h : 0 < L := by linarith
  have d := decay hl hd
  have q : (∑ j ∈ Finset.range n, (J/L^3)^j) ≤ 2 := by
    have p := d.1.trans d.2
    have e := geom_sum_mul_neg (J/L^3) n
    have b : 0 ≤ ∑ j ∈ Finset.range n, (J/L^3)^j :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith only [e,mul_nonneg b (sub_nonneg.mpr p),
      pow_nonneg (div_nonneg hj (pow_nonneg h.le 3)) n]
  simp_rw [shell_identity ha hl,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left q (mul_nonneg (sq_nonneg a) hr)]

#print axioms XuGap.SeaMeasured.shell
#print axioms XuGap.SeaMeasured.shell_identity
#print axioms XuGap.SeaMeasured.decay
#print axioms XuGap.SeaMeasured.shell_sum

end XuGap.SeaMeasured
