import SeaFour.Order
import SeaFour.Words

/-! A one-slot subtraction in each of the four original positions. -/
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
variable (r : FixedRegulator) (U : r.gaugeConfig)
variable (f g h k : Row r.geometry.n) (m : ℝ)
variable {A t : ℝ} (f' : Row r.geometry.n)

theorem positioned_difference (i : Fin 4)
    (b : PathBound t A 7 (wordAt r U (f-f') g h k)) :
    PathBound t A 7 (fun x => positioned r U f g h k i x - positioned r U f' g h k i x) := by
  have p := prod_path (multiplier ((-1:ℂ)^i.val) (show ‖(-1:ℂ)^i.val‖ ≤ 1 by
    rw [norm_pow,norm_neg,norm_one,one_pow]) t) b
  rw [zero_add,one_mul] at p
  apply extend_path p
  intro x _
  rw [reorder,reorder,← mul_sub,defect_word]

theorem free_slot {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (F : ι → Row r.geometry.n) (H : κ → Row r.geometry.n) {D : ℝ}
    (a : Words r U I J F H t D A)
    (v : ι → ℂ) (x y : κ → ℂ)
    (b : ∑ i ∈ I, ‖v i‖^2 ≤ 1) (d : ∑ i ∈ J, ‖x i‖^2 ≤ 1)
    (e : ∑ i ∈ J, ‖y i‖^2 ≤ 1)
    (s : ‖col k‖^2 ≤ D)
    (defect : f-f' = synthesis I F v)
    (z : g = synthesis J H x) (w : h = synthesis J H y) (i : Fin 4) :
    PathBound t (3*A) 7 (fun m => positioned r U f g h k i m - positioned r U f' g h k i m) := by
  apply positioned_difference
  rw [defect,z,w]
  exact a v x y b d e k s

#print axioms XuGap.SeaFour.positioned_difference
#print axioms XuGap.SeaFour.free_slot

end XuGap.SeaFour
