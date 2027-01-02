import Su2Weighted.TraceLift
import XuGap.WardSeries

/-! Complex analyticity of rectangular sums and products, inversion at units, and the literal binomial sign at an arbitrary matrix in the open slack ball. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I J K E : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E}

theorem analytic_linear {F G : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ F]
    (L : F →ₗ[ℂ] G) {P : E → F} (h : AnalyticAt ℂ P x) :
    AnalyticAt ℂ (fun y => L (P y)) x :=
  (L.toContinuousLinearMap.analyticAt _).comp h

omit [DecidableEq I] in
theorem analytic_matrix {A : E → Matrix I J ℂ} (h : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) :
    AnalyticAt ℂ A x := by
  have ha : AnalyticAt ℂ (fun z i j => A z i j) x :=
    AnalyticAt.pi (f:=fun i z j => A z i j)
      (fun i => AnalyticAt.pi (f:=fun j z => A z i j) (h i))
  exact analytic_linear (Matrix.ofLinearEquiv ℂ).toLinearMap ha

omit [DecidableEq I] in
theorem analytic_entry {A : E → Matrix I J ℂ} (h : AnalyticAt ℂ A x) (i j) :
    AnalyticAt ℂ (fun z => A z i j) x :=
  analytic_linear (Matrix.entryLinearMap ℂ ℂ i j) h

theorem analytic_transpose {A : E → Matrix I J ℂ} (h : AnalyticAt ℂ A x) :
    AnalyticAt ℂ (fun z => (A z)ᵀ) x :=
  analytic_linear (Matrix.transposeLinearEquiv I J ℂ ℂ).toLinearMap h

omit [DecidableEq I] in
theorem analytic_product {A : E → Matrix I J ℂ} {B : E → Matrix J K ℂ}
    (h : AnalyticAt ℂ A x) (k : AnalyticAt ℂ B x) :
    AnalyticAt ℂ (fun z => A z * B z) x := by
  apply analytic_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.univ.analyticAt_sum
    (f:=fun m z => A z i m * B z m j) fun m _ =>
      (analytic_entry h i m).fun_mul (analytic_entry k m j)

theorem analytic_inverse {A : E → Matrix I I ℂ} (h : AnalyticAt ℂ A x) (ha : IsUnit (A x)) :
    AnalyticAt ℂ (fun z => (A z)⁻¹) x := by
  have hinv : AnalyticAt ℂ Ring.inverse (A x) := analyticAt_inverse ha.unit
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact hinv.comp h

theorem analytic_dirac [NeZero n] {H : E → Op n} (m : ℝ)
    (ha : AnalyticAt ℂ H x) (h : ‖slack (H x)‖ < 1) :
    AnalyticAt ℂ (fun z => dirac m (H z)) x := by
  have hs : AnalyticAt ℂ (fun z => slack (H z)) x := by
    simp only [slack,pow_two]
    exact analyticAt_const.fun_sub (analyticAt_const.fun_smul (ha.fun_mul ha))
  have hw := (Measured.series_analytic _ h).comp (f:=fun z => slack (H z)) (x:=x) hs
  unfold dirac polarity
  exact analyticAt_const.fun_add (analyticAt_const.fun_smul (analyticAt_const.fun_smul
    (analyticAt_const.fun_add (analyticAt_const.fun_mul
      ((analyticAt_const.fun_smul ha).fun_mul hw)))))

end XuGap.Su2Construction.Weighted
end
