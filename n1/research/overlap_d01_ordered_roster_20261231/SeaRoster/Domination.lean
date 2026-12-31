import SeaRoster.Polynomials

/-! A roster bound may be taken before summing. Slot choices can depend on the entire profile. -/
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
theorem dominate {B : α → α → γ → γ → ℝ} {C : γ → γ → ℝ}
    (P : α → Prop) (q : ∀ a b u v, 0 ≤ B a b u v) (w : ∀ u v, 0 ≤ C u v)
    (cap : ∀ a b, P a → P b → ∀ u v, B a b u v ≤ C u v)
    (j : ℕ) (f : Fin (2*j) → α) (p : Fin (2*j) → γ) (h : ∀ i, P (f i)) :
    majorant B j f p ≤ majorant (fun (_ _ : Unit) => C) j (fun _ => ()) p := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [majorant,majorant]
    have v : ∀ i, P (take f i) := fun i => h (Fin.castAdd 2 i)
    have z : P (tip f) := h _
    have y : P (nextToLast f) := h _
    refine add_le_add (mul_le_mul (cap _ _ z y _ _) (ih _ _ v) (majorant_nn q _ _ _) (w _ _)) ?_
    apply Finset.sum_le_sum
    intro i _
    have e : ∀ l, P (bump f i l) := by
      intro l
      by_cases a : l = i
      · subst l
        simpa only [bump,Function.update_self] using y
      simpa only [bump,Function.update_of_ne a] using v l
    have u : bump (fun _ : Fin (2*j+2) => ()) i = fun _ => () := Subsingleton.elim _ _
    erw [u]
    exact mul_le_mul (cap _ _ z (v i) _ _) (ih _ _ e) (majorant_nn q _ _ _) (w _ _)

#print axioms XuGap.SeaRoster.dominate

end XuGap.SeaRoster
