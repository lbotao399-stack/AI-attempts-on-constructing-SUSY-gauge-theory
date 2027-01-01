import SeaRoster.Expansion
import SeaRoster.Polynomials
import SeaRoster.Diagonal

/-! Wick expansion of the actual projected Berezin word with a single vacuum outside. -/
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
def inverseLine (m : ℝ) (f g : Row n) (c e : Colour U) : ℂ :=
  line (SeaRows.raw U m) (painted f c) (painted g e)

include ax in
theorem resolved (j : ℕ) (f : Fin (2*j) → Row n) (p : Profile U (2*j)) :
    slice f p x = vacuum U x * expansion (inverseLine x) j f p := by
  induction j with
  | zero =>
    rw [expansion,mul_one]
    unfold slice
    rw [show (fun i => painted (f i) (p i)) = (fun i : Fin 0 => (Fin.elim0 i : Row n)) by
      funext i; exact Fin.elim0 i]
    exact fieldWord_empty _ _
  | succ j ih =>
    rw [native_step ax,expansion,mul_sub,Finset.mul_sum]
    apply congrArg₂ (· - ·)
    · rw [ih,mul_left_comm]
      rfl
    apply Finset.sum_congr rfl
    intro i _
    rw [ih,mul_left_comm]
    rfl

def turns (m : ℝ) (f g : Row n) (c e : Colour U) := stroke f g c e m

def normal (f : Fin (2*d) → Row n) (p : Profile U (2*d)) (m : ℝ) :=
  expansion (turns m) d f p

#print axioms XuGap.SeaRoster.inverseLine
#print axioms XuGap.SeaRoster.resolved
#print axioms XuGap.SeaRoster.turns
#print axioms XuGap.SeaRoster.normal

end XuGap.SeaRoster
