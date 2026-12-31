import SeaRoster.MatrixPath
import SeaRoster.Diagonal
import SeaRoster.Interior
import SeaRoster.Homogeneity

/-! Single-height prices include the contact and the varying inverse. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
def price (t : ℝ) (f g : Row n) (c e : Colour U) : ℝ :=
  if c = e then (1 + SeaLocal.weight t c) * gain U f (opposite g) c else 0

def undivided (t : ℝ) (f g : Row n) (c e : Colour U) : ℝ :=
  if c = e then width U f (opposite g) c t else 0

theorem price_nn (t : ℝ) (f g : Row n) (c e : Colour U) : 0 ≤ price t f g c e := by
  unfold price
  split
  · exact mul_nonneg (add_nonneg zero_le_one (weight_nonneg _ _)) (gain_nn _ _ _ _)
  exact le_rfl

include ax in
theorem raw_price (f g : Row n) (c e : Colour U) :
    undivided x f g c e = root c x * root e x * price x f g c e := by
  by_cases h : c = e
  · subst e
    rw [undivided,if_pos rfl,price,if_pos rfl,← sq,root_sq,← mul_assoc,
      mul_add,mul_one,weight_eq ax,add_comm,width]
  simp only [undivided,price,if_neg h,mul_zero]

include ax in
theorem stroke_path (f g : Row n) (c e : Colour U) :
    PathBound x (undivided x f g c e) 3 (fun m => turns m f g c e) := by
  by_cases h : c = e
  · simp only [undivided,turns,stroke,if_pos h]
    exact line_path ax.1 c.property f (opposite g) plain ax.2.1.le ax.2.2
  simp only [undivided,turns,stroke,if_neg h]
  exact ⟨le_rfl,by norm_num,fun _ _ => by simp,fun _ _ _ _ _ => by simp [SeaChiral.length]⟩

include ax in
theorem smooth_bound (f : Fin (2*d) → Row n) (p : Profile U (2*d)) :
    PathBound x (toll p x * majorant (price x) d f p) (3*d) (normal f p) := by
  rw [toll,← majorant_scale (fun c : Colour U => root c x) (raw_price ax)]
  exact bound_expansion turns (undivided x) (stroke_path ax) d f p

#print axioms XuGap.SeaRoster.price
#print axioms XuGap.SeaRoster.undivided
#print axioms XuGap.SeaRoster.price_nn
#print axioms XuGap.SeaRoster.raw_price
#print axioms XuGap.SeaRoster.stroke_path
#print axioms XuGap.SeaRoster.smooth_bound

end XuGap.SeaRoster
