import ExactContacts.SeriesMeasure
import ExactContacts.DetControl
import ExactContacts.IntegralDisk

/-!
# Transfer volume-exponential determinant weights with a common real parameter
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame)
variable (W : WilsonFrame (Slot n))

open MeasureTheory
variable [NeZero n]

theorem det_diff {I : Type} [Fintype I] [DecidableEq I]
    {D : ℂ → Matrix I I ℂ} (d : DifferentiableAt ℂ D z) :
    DifferentiableAt ℂ (fun w => (D w).det) z := by
  have q (i j : I) : DifferentiableAt ℂ (fun w => D w i j) z :=
    (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.differentiableAt.comp z d
  simp only [Matrix.det_apply']
  exact DifferentiableAt.sum fun σ _ => (differentiableAt_const _).mul
    (DifferentiableAt.finset_prod fun i _ => q _ _)

theorem det_cont {X : Type*} [TopologicalSpace X] {S : Set X} {I : Type} [Fintype I]
    [DecidableEq I] {D : X → Matrix I I ℂ} (d : ContinuousOn D S) :
    ContinuousOn (fun w => (D w).det) S :=
  (continuous_id.matrix_det (R:=ℂ) (n:=I)).comp_continuousOn d

theorem det_cap (p : Usable r) (e : ‖slack W.H‖ ≤ 1023/1024)
    (a : U ∈ patch 1 r) (h : ‖z‖ < 2) :
    ‖(dirac W U z).det‖ ≤ ((897:ℝ)^12)^(n^4) := by
  have w := det_op 897 (by norm_num) (dirac_norm W p e a h)
  rwa [show Fintype.card (Slot n) = 12*n^4 by simp [Slot,Site]; ring,pow_mul] at w

theorem det_readable (p : Usable r) (e : ‖slack W.H‖ ≤ 1023/1024) (h : ‖z‖ < 2) :
    AEStronglyMeasurable (fun U => (dirac W U z).det)
      ((linkMeasure n).restrict (patch 1 r)) :=
  (det_cont (dirac_continuous W p e h)).aestronglyMeasurable (patch_measurable _ _)

end ExactContacts.Radial
