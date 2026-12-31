import SeaFour.Panel
import SeaFour.Rule

/-! Embed physical rows without choosing a basis in any repeated height. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaMeasured
variable {n : ℕ} [NeZero n] (U : Config n) (g k : Row n)
variable {ι κ : Type*} (I : Finset ι) (J : Finset κ)
variable {D t : ℝ} (v : ι → ℂ) (w : κ → ℂ)
variable (a : ∑ i ∈ I, ‖v i‖^2 ≤ 1) (b : ∑ i ∈ J, ‖w i‖^2 ≤ 1)
variable (l : ‖col g‖^2 ≤ D) (s : ‖col k‖^2 ≤ D)

theorem right_total :
    (∑ c ∈ spectrumRows U, component U (dual (opposite g)) c ^ 2) = ‖col g‖^2 := by
  change (∑ c ∈ spectrumRows U, ‖act (heightProjection U c) (SeaRows.dual (opposite g))‖ ^ 2)
    = ‖col g‖^2
  rw [parseval,dual_norm,opposite_norm]

include l s in
theorem fixed_right :
    ∑ c ∈ spectrumRows U, ∑ d ∈ spectrumRows U,
      rightSize U (fun _ _ => opposite g) (fun _ _ => opposite k) c d ^ 2 ≤ D ^ 2 := by
  simp only [rightSize,mul_pow,← Finset.mul_sum,← Finset.sum_mul,right_total]
  rw [sq D]
  exact mul_le_mul l s (sq_nonneg _) ((sq_nonneg _).trans l)

def standard (a : ∑ i ∈ I, ‖v i‖^2 ≤ 1) (b : ∑ i ∈ J, ‖w i‖^2 ≤ 1)
    (l : ‖col g‖^2 ≤ D) (s : ‖col k‖^2 ≤ D) (ht : 0 < t) : Panel U I J t D where
  left := fun _ _ => v
  second := fun _ _ => w
  K := fun _ _ => opposite g
  L := fun _ _ => opposite k
  firstMark := fun _ _ => plain
  secondMark := fun _ _ => plain
  walk := fun _ _ => ⟨0,fun _ => 0,monotone_const,le_rfl,ht.le⟩
  unit := fun _ _ _ _ => a
  other := fun _ _ _ _ => b
  joint := fixed_right U g k l s

#print axioms XuGap.SeaFour.right_total
#print axioms XuGap.SeaFour.fixed_right
#print axioms XuGap.SeaFour.standard

end XuGap.SeaFour
