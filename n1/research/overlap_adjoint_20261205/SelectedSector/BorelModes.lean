import SelectedSector.EventModes
import SelectedSector.GridDense

/-! The generated sigma algebra contains the Borel sets in the joint
spectrum, by the four actual lower components. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


theorem measurable_components {Y : Type} [MeasurableSpace Y] {w : Y → FourMomentum}
    (h : ∀ j : Fin 4, Measurable (fun y => component j (w y))) : Measurable w := by
  have he : w = (fun y => ∑ j, component j (w y) • coordinateAxis j) := funext fun y =>
    (axis_sum (w y)).symm
  rw [he]
  exact Finset.measurable_sum _ fun j _ => (h j).smul measurable_const

theorem mode_measurable :
    @Measurable FourMomentum FourMomentum modeSpace _ id := by
  apply @measurable_components FourMomentum modeSpace id
  intro j
  apply measurable_of_Iic
  intro d
  change Modes (spectralEvent (component j ⁻¹' Iic d))
  exact Modes.half j d

theorem Modes.event {A : Set FourMomentum} (h : MeasurableSet A) :
    Modes (spectralEvent A) := mode_measurable h

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {d e : ℝ}

theorem event_square (S : JointSpectrum H) {A : Set FourMomentum}
    (h : MeasurableSet A) (x : H) :
    (⟪x,S.read (spectralEvent A) x⟫_ℂ).re = ‖S.read (spectralEvent A) x‖^2 := by
  have he : (fun p => star (spectralEvent A p)) = spectralEvent A := by
    funext p
    by_cases hp : p ∈ A <;> simp [spectralEvent,hp]
  have ha : (fun p => spectralEvent A p * spectralEvent A p) = spectralEvent A := by
    funext p
    by_cases hp : p ∈ A <;> simp [spectralEvent,hp]
  have hb := spectralEvent_bounded h
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),S.starLaw hb,he,←ContinuousLinearMap.mul_apply,
    ←S.mul hb hb,ha]
  rfl

#print axioms XuGap.SelectedSector.measurable_components
#print axioms XuGap.SelectedSector.mode_measurable
#print axioms XuGap.SelectedSector.Modes.event
#print axioms XuGap.SelectedSector.event_square
end XuGap.SelectedSector
