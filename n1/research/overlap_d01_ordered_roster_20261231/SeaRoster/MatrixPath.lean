import SeaRoster.Polynomials

/-! The normalized variation cost is three per contracted pair. -/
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
theorem bound_expansion {t : ℝ}
    (A : ℝ → α → α → γ → γ → ℂ) (Q : α → α → γ → γ → ℝ)
    (h : ∀ f g u v, PathBound t (Q f g u v) 3 (fun m => A m f g u v))
    (j : ℕ) (f : Fin (2*j) → α) (p : Fin (2*j) → γ) :
    PathBound t (majorant Q j f p) (3*j) (fun m => expansion (A m) j f p) := by
  induction j with
  | zero =>
    simpa only [expansion,majorant,Nat.cast_zero,mul_zero] using
      multiplier 1 (show ‖(1:ℂ)‖ ≤ 1 by simp) t
  | succ j ih =>
    simp only [expansion,majorant]
    rw [show 3*((j+1:ℕ):ℝ) = 3+3*j by push_cast; ring]
    refine signed_path (prod_path (h _ _ _ _) (ih _ _)) ?_
    apply series _ (fun i m => A m (tip f) (take f i) (tip p) (take p i) *
      expansion (A m) j (bump f i) (bump p i)) _ (by positivity)
    exact fun i _ => prod_path (h _ _ _ _) (ih _ _)

#print axioms XuGap.SeaRoster.bound_expansion

end XuGap.SeaRoster
