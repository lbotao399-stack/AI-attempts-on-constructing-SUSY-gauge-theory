import SeaLocal.Slope

/-! Norm identities for a single native coordinate, retaining multiplicities at collisions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (h : x ≤ y)

def component (U : Config n) (v : Vec n) (c : ℝ) : ℝ :=
  ‖act (heightProjection U c) v‖
def speed (U : Config n) (x : ℝ) (v : Vec n) (c : ℝ) : ℝ :=
  ‖act (star (center U x)) (act (heightProjection U c) v)‖
def work (U : Config n) (x : ℝ) (v : Vec n) : ℝ := ‖act (star (center U x)) v‖ ^ 2

theorem speed_nonneg (U : Config n) (x : ℝ) (v : Vec n) (c : ℝ) :
    0 ≤ speed U x v c := norm_nonneg _

theorem work_nonneg (U : Config n) (x : ℝ) (v : Vec n) :
    0 ≤ work U x v := sq_nonneg _

include ax

theorem work_total (v : Vec n) :
    ∑ c ∈ spectrumRows U, speed U x v c ^ 2 = work U x v := by
  unfold speed work
  simp only [← apply_mul (star (center U x)),← (height_commutes (energy_adj (energy_center ax)) _).eq,
    apply_mul (heightProjection U _),parseval]

theorem speed_square (v : Vec n) (c : ℝ) :
    cost x c * speed U x v c ^ 2 = (1-c^2) * component U v c ^ 2 :=
  center_norm ax c v

theorem speed_eq (v : Vec n) (c : ℝ) :
    speed U x v c ^ 2 = intensity x c * component U v c ^ 2 := by
  rw [intensity,div_mul_eq_mul_div,eq_div_iff (cost_pos ax c).ne',mul_comm]
  exact speed_square ax _ _

theorem from_power (f : Row n) : power U x f = x * work U x (dual f) := power_eq ax _

#print axioms XuGap.SeaLocal.component
#print axioms XuGap.SeaLocal.speed
#print axioms XuGap.SeaLocal.work
#print axioms XuGap.SeaLocal.speed_nonneg
#print axioms XuGap.SeaLocal.work_nonneg
#print axioms XuGap.SeaLocal.work_total
#print axioms XuGap.SeaLocal.speed_square
#print axioms XuGap.SeaLocal.speed_eq
#print axioms XuGap.SeaLocal.from_power

end XuGap.SeaLocal
