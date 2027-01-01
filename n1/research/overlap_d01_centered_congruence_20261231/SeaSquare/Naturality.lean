import SeaRoster.Result

/-! An arbitrary change of rows acts on both ends of every ordered pair. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {α γ η : Type*} {k : ℕ}
variable (F : α → η)
theorem bump_map (f : Fin (k+2) → α) (i : Fin k) :
    bump (F ∘ f) i = F ∘ bump f i := by
  funext l
  by_cases q : l = i
  · subst l
    simp only [bump,Function.comp_apply,Function.update_self]
    rfl
  simp [bump,q,take]

theorem expansion_map {A : η → η → γ → γ → ℂ} {B : α → α → γ → γ → ℂ}
    (h : ∀ f g c e, A (F f) (F g) c e = B f g c e)
    (j : ℕ) (f : Fin (2*j) → α) (p : Fin (2*j) → γ) :
    expansion A j (F ∘ f) p = expansion B j f p := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [expansion,expansion]
    apply congrArg₂ (· - ·)
    · exact congrArg₂ (· * ·) (h (tip f) (nextToLast f) (tip p) (nextToLast p))
        (ih (take f) (take p))
    apply Finset.sum_congr rfl
    intro i _
    rw [bump_map,ih]
    exact congrArg (· * _) (h (tip f) (take f i) (tip p) (take p i))

#print axioms XuGap.SeaSquare.bump_map
#print axioms XuGap.SeaSquare.expansion_map

end XuGap.SeaSquare
