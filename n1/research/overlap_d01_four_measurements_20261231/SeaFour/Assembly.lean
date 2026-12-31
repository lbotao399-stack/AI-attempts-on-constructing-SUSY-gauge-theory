import SeaFour.Atom
import SeaFour.Param

/-! Assemble the three signed matchings. The excluded kernel cancels in their sum. -/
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
variable (f g h k : Row n) (ax : Active β U x)
def block (U : Config n) (f g h k : Row n) (c d m : ℝ) :=
  atom U f (opposite g) h (opposite k) c d plain plain m

def assembly (U : Config n) (f g h k : Row n) (c d m : ℝ) :=
  block U f g h k c d m - block U f h g k c d m + block U f k g h c d m

include a hc hd in
theorem assembly_cont : Continuous (assembly U f g h k c d) := by
  exact ((atom_cont a hc hd f (opposite g) h (opposite k) plain plain).sub
    (atom_cont a hc hd f (opposite h) g (opposite k) plain plain)).add
    (atom_cont a hc hd f (opposite k) g (opposite h) plain plain)

include ax hc hd in
theorem block_eq (w : Available U c d) (px : 0 ≤ (vacuum U x).re) :
    block U f g h k c d x =
      vacuum U x * (slotLine U x c f g * slotLine U x d h k) := by
  rw [block,atom_eq hc hd _ _ _ _ _ _ ax w px,plain_eq _ _ ax,plain_eq _ _ ax,
    inverse_partner,inverse_partner]
  rfl

include ax hc hd in
theorem assembly_eq (px : 0 ≤ (vacuum U x).re) :
    assembly U f g h k c d x = vacuum U x * (
      slotLine U x c f g * slotLine U x d h k -
      slotLine U x c f h * slotLine U x d g k +
      slotLine U x c f k * slotLine U x d g h) := by
  by_cases w : Available U c d
  · unfold assembly
    rw [block_eq hc hd _ _ _ _ ax w px, block_eq hc hd _ _ _ _ ax w px,
      block_eq hc hd _ _ _ _ ax w px, mul_add, mul_sub]
  obtain ⟨rfl,rfl,v⟩ := missing ax.1 hc w
  have z := rank_two_cancel f g h k ax v
  rw [bracket] at z
  simp only [assembly,block,atom,if_neg w,sub_self,add_zero,z,mul_zero]

#print axioms XuGap.SeaFour.block
#print axioms XuGap.SeaFour.assembly
#print axioms XuGap.SeaFour.assembly_cont
#print axioms XuGap.SeaFour.block_eq
#print axioms XuGap.SeaFour.assembly_eq

end XuGap.SeaFour
