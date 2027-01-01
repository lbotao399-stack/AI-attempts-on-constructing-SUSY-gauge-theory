import SeaFour.Atom

/-! A single endpoint cost suffices for an entire two-height path. -/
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
variable (f k h l : Row n) (b e : Mark) (ax : Active β U x)
def bill (U : Config n) (f k : Row n) (c t : ℝ) :=
  (SeaLocal.weight t c + 1) * gain U f k c

theorem bill_nn (U : Config n) (f k : Row n) (c t : ℝ) :
    0 ≤ bill U f k c t :=
  mul_nonneg (add_nonneg (weight_nonneg _ _) zero_le_one) (gain_nn _ _ _ _)

include ax in
theorem width_paid (c : ℝ) :
    width U f k c x = radius c x * bill U f k c x := by
  rw [width,bill,← mul_assoc,mul_add,mul_one,weight_eq ax]

include hc hd ax in
theorem atom_path (px : 0 ≤ (vacuum U x).re) :
    PathBound x ((vacuum U x).re * (bill U f k c x * bill U h l d x)) 7
      (atom U f k h l c d b e) := by
  by_cases w : Available U c d
  · have s := prod_path (reserve_path ax.1 c d ax.2.1.le)
      (prod_path (line_path ax.1 hc f k b ax.2.1.le ax.2.2)
        (line_path ax.1 hd h l e ax.2.1.le ax.2.2))
    rw [width_paid f k ax,width_paid h l ax] at s
    rw [show reserve U c d x * (radius c x * bill U f k c x *
        (radius d x * bill U h l d x)) =
        (vacuum U x).re * (bill U f k c x * bill U h l d x) by
      rw [← reserve_eq hc hd ax w px]
      ring] at s
    unfold atom
    simp only [if_pos w]
    norm_num at s
    exact s
  have v := mul_nonneg px (mul_nonneg (bill_nn U f k c x) (bill_nn U h l d x))
  unfold atom
  simp only [if_neg w]
  exact ⟨v,by norm_num,fun _ _ => by simpa using v,fun _ _ _ _ _ => by
    simpa [SeaChiral.length] using (mul_nonneg (show 0 ≤ (7:ℝ) by norm_num) v)⟩

#print axioms XuGap.SeaFour.bill
#print axioms XuGap.SeaFour.bill_nn
#print axioms XuGap.SeaFour.width_paid
#print axioms XuGap.SeaFour.atom_path

end XuGap.SeaFour
