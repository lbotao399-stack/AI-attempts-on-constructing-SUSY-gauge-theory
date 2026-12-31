import SeaFour.Curve

/-! A fixed pair selector distinguishes a centered insertion from its once-only unit contact. -/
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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
variable (f k : Row n) (ax : Active β U x)
structure Mark where
  scale : ℝ
  coeff : ℂ
  direct : ℂ
  lower : 0 ≤ scale
  upper : scale ≤ 1
  size : ‖coeff‖ ≤ 1
  cap : ‖direct‖ ≤ 1

def plain : Mark := ⟨1,1,1,zero_le_one,le_rfl,by simp,by simp⟩
def bareLine : Mark := ⟨0,1,0,le_rfl,zero_le_one,by simp,by simp⟩

def damp (b : Mark) (m : ℝ) := 1-b.scale*m

def reading (U : Config n) (f k : Row n) (c : ℝ) (b : Mark) (m : ℝ) : ℂ :=
  (damp b m:ℂ) * (b.coeff * turn U f k c m) +
    (radius c m:ℂ) * (b.direct * contactAt U f k c)

def measuredLine (U : Config n) (f k : Row n) (c : ℝ) (b : Mark) (m : ℝ) : ℂ :=
  (damp b m:ℂ) * (b.coeff * piece U (center U m) f (partnerRow k) c) +
    b.direct * piece U 1 f (partnerRow k) c

include a hc in
theorem read_cont (b : Mark) : Continuous (reading U f k c b) := by
  have w : Continuous (damp b) := by unfold damp; fun_prop
  exact (Complex.continuous_ofReal.comp w).mul (continuous_const.mul (turn_cont a hc f k))
    |>.add ((Complex.continuous_ofReal.comp (radius_cont c)).mul continuous_const)

theorem unit_line (U : Config n) (c : ℝ) :
    piece U 1 f (partnerRow k) c = contactAt U f k c := by
  rw [piece,mul_one,line_inner,mate_conjugate,contactAt,project_inner]

include ax hc in
theorem read_eq (b : Mark) :
    reading U f k c b x = (radius c x:ℂ) * measuredLine U f k c b x := by
  rw [reading,measuredLine,turn_eq hc f k ax,unit_line]
  ring

include ax in
theorem plain_eq (c : ℝ) :
    measuredLine U f k c plain x = piece U (SeaRows.raw U x) f (partnerRow k) c := by
  rw [← marked_raw ax]
  simp [measuredLine,damp,plain,marked]

theorem bare_eq (U : Config n) (c x : ℝ) :
    measuredLine U f k c bareLine x = piece U (center U x) f (partnerRow k) c := by
  simp [measuredLine,damp,bareLine]

#print axioms XuGap.SeaFour.Mark
#print axioms XuGap.SeaFour.plain
#print axioms XuGap.SeaFour.bareLine
#print axioms XuGap.SeaFour.damp
#print axioms XuGap.SeaFour.reading
#print axioms XuGap.SeaFour.measuredLine
#print axioms XuGap.SeaFour.read_cont
#print axioms XuGap.SeaFour.unit_line
#print axioms XuGap.SeaFour.read_eq
#print axioms XuGap.SeaFour.plain_eq
#print axioms XuGap.SeaFour.bare_eq

end XuGap.SeaFour
