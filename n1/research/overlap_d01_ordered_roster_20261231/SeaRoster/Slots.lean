import SeaFour.Result

/-! Split the final two slots, preserving their order. -/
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
variable {α γ : Type*} {k d : ℕ}
def take (f : Fin (k+2) → α) (i : Fin k) := f (Fin.castAdd 2 i)
def nextToLast (f : Fin (k+2) → α) := f (Fin.natAdd k (0 : Fin 2))
def tip (f : Fin (k+2) → α) := f (Fin.natAdd k (1 : Fin 2))
def bump (f : Fin (k+2) → α) (i : Fin k) := Function.update (take f) i (nextToLast f)
def extend (f : Fin k → α) (u v : α) : Fin (k+2) → α := Fin.addCases f ![u,v]

theorem join (f : Fin (k+2) → α) :
    extend (take f) (nextToLast f) (tip f) = f := by
  funext i
  refine Fin.addCases (m:=k) (n:=2) ?_ ?_ i
  · intro j
    simp [extend,take]
  intro j
  fin_cases j <;> simp [extend,nextToLast,tip]

theorem take_extend (f : Fin k → α) (u v : α) : take (extend f u v) = f := by
  funext i
  simp [take,extend]

theorem next_extend (f : Fin k → α) (u v : α) : nextToLast (extend f u v) = u := by
  simp [nextToLast,extend]

theorem tip_extend (f : Fin k → α) (u v : α) : tip (extend f u v) = v := by
  simp [tip,extend]

theorem swap_at (f : Fin k → α) (i : Fin k) (z : α) :
    Function.update (Function.update f i z) i (f i) = f := by simp

#print axioms XuGap.SeaRoster.take
#print axioms XuGap.SeaRoster.nextToLast
#print axioms XuGap.SeaRoster.tip
#print axioms XuGap.SeaRoster.bump
#print axioms XuGap.SeaRoster.extend
#print axioms XuGap.SeaRoster.join
#print axioms XuGap.SeaRoster.take_extend
#print axioms XuGap.SeaRoster.next_extend
#print axioms XuGap.SeaRoster.tip_extend
#print axioms XuGap.SeaRoster.swap_at

end XuGap.SeaRoster
