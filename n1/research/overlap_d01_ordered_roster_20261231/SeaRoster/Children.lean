import SeaRoster.Polynomials
import SeaRoster.Independent

/-! Separate each contracted edge from the remaining profile with the original slot permutation. -/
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
variable (flag : γ → Bool)
variable [Fintype γ] {T H : ℝ}
variable (Q : α → α → γ → γ → ℝ) (f : Fin (2*d+2) → α)
def part (j s : ℕ) (v : Fin (2*j) → α) :=
  ∑ p : Fin (2*j) → γ, gate flag s p (majorant Q j v p)

def subtotal (s : ℕ) (u v : α) (g : Fin (2*d) → α) :=
  ∑ x, ∑ y, ∑ p : Fin (2*d) → γ, together flag s (Q u v) (majorant Q d g) x y p

theorem split_bound (s : ℕ) :
    part flag Q (d+1) s f =
      subtotal flag Q s (tip f) (nextToLast f) (take f) +
        ∑ i : Fin (2*d), subtotal flag Q s (tip f) (take f i) (bump f i) := by
  simp only [part,gate,majorant,passes_add,passes_sum,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · refine Eq.trans ?_ (sum_last
      (together flag s (Q (tip f) (nextToLast f)) (majorant Q d (take f))))
    apply Finset.sum_congr rfl
    intro p _
    rw [end_count]
    rfl
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  refine Eq.trans ?_ (sum_other i
    (together flag s (Q (tip f) (take f i)) (majorant Q d (bump f i))))
  apply Finset.sum_congr rfl
  intro p _
  rw [move_count flag p i]
  rfl

#print axioms XuGap.SeaRoster.part
#print axioms XuGap.SeaRoster.subtotal
#print axioms XuGap.SeaRoster.split_bound

end XuGap.SeaRoster
