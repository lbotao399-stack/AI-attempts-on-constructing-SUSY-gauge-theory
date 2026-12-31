import SeaRoster.Result

/-! Additive movement charges follow the same slot permutation as the Pfaffian recursion. -/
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
variable {α γ : Type*} {k : ℕ}
variable (w : γ → ℝ)

def movement (p : Fin k → γ) := ∑ i, w (p i)

theorem end_sum (p : Fin (k+2) → γ) :
    movement w p = w (tip p) + w (nextToLast p) + movement w (take p) := by
  have e := rotate_product (fun c => Multiplicative.ofAdd (w c)) p
  apply Multiplicative.ofAdd.injective
  simpa only [movement,ofAdd_sum,ofAdd_add] using e

theorem shift_sum (p : Fin (k+2) → γ) (i : Fin k) :
    movement w p = w (tip p) + w (take p i) + movement w (bump p i) := by
  have e := move_product (fun c => Multiplicative.ofAdd (w c)) p i
  apply Multiplicative.ofAdd.injective
  simpa only [movement,ofAdd_sum,ofAdd_add] using e

theorem variable_bound {t : ℝ}
    (A : ℝ → α → α → γ → γ → ℂ) (Q : α → α → γ → γ → ℝ)
    (hw : ∀ c, 0 ≤ w c)
    (h : ∀ f g u v, PathBound t (Q f g u v) (w u + w v) (fun m => A m f g u v))
    (j : ℕ) (f : Fin (2*j) → α) (p : Fin (2*j) → γ) :
    PathBound t (majorant Q j f p) (movement w p) (fun m => expansion (A m) j f p) := by
  induction j with
  | zero =>
    simpa only [expansion,majorant,movement,Nat.mul_zero,Finset.univ_eq_empty,
      Finset.sum_empty] using multiplier 1 (show ‖(1:ℂ)‖ ≤ 1 by simp) t
  | succ j ih =>
    simp only [expansion,majorant]
    apply signed_path
    · rw [end_sum]
      exact prod_path (h _ _ _ _) (ih _ _)
    apply series _ (fun i m => A m (tip f) (take f i) (tip p) (take p i) *
      expansion (A m) j (bump f i) (bump p i)) _ (Finset.sum_nonneg (fun _ _ => hw _))
    intro i _
    erw [← show movement w p = ∑ l, w (p l) from rfl,shift_sum w p i]
    exact prod_path (h _ _ _ _) (ih _ _)

#print axioms XuGap.SeaSquare.movement
#print axioms XuGap.SeaSquare.end_sum
#print axioms XuGap.SeaSquare.shift_sum
#print axioms XuGap.SeaSquare.variable_bound

end XuGap.SeaSquare
