import MovingEquation

/-! The original clipped off-support extension suffices.
The input Dirac map and the Riesz identification incur no
measurability hypothesis on the admitted histories. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1AdmittedPolarityU01
open scoped Matrix.L2OpNorm
variable {n : ℕ}

theorem column_continuous : Continuous (column (n := n)) :=
  (PiLp.continuous_equiv_symm 2 (fun _ : Slot n => ℂ)).comp continuous_star

theorem row_continuous : Continuous (row (n := n)) :=
  continuous_star.comp (PiLp.continuous_equiv 2 (fun _ : Slot n => ℂ))

variable [NeZero n]

def extended (U : Config n) : Fine n →L[ℂ] Fine n :=
  (Matrix.toEuclideanLin ((1/2:ℂ) • (1+chir*polarityExtension (wilsonH U)))).toContinuousLinearMap

theorem extended_continuous : Continuous (extended (n := n)) := by
  let L : Op n →ₗ[ℂ] (Fine n →L[ℂ] Fine n) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hc : Continuous (fun U : Config n =>
      (1/2:ℂ) • (1+chir*polarityExtension (wilsonH U))) :=
    continuous_const.smul (continuous_const.add (continuous_const.mul
      (polarityExtension_continuous.comp wilsonH_continuous)))
  exact L.continuous_of_finiteDimensional.comp hc

theorem extended_admitted (β : ℝ) (U : Config n) (ha : gaugeDensity β U ≠ 0) :
    extended U = (dirac U).toContinuousLinearMap := by
  rw [extended,polarityExtension_eq_actual β U (actual_slack_admitted β U ha)]
  rfl

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

omit [NeZero n] in
theorem column_history {h : ℝ} (hh : 0 < h)
    (D : Ω → Fine n →L[ℂ] Fine n) (hD : Measurable D)
    (B : Ω → Fine n →L[ℂ] Fine m) (hB : Measurable B)
    (F : Ω → Fine n →ₗ[ℂ] Fine n)
    (hF : ∀ ω x, ∃ z w, Relation h ((D ω,B ω),x) (F ω x,z,w)) :
    ∀ f : Ω → Slot n → ℂ, Measurable f →
      Measurable (fun ω => row (F ω (column (f ω)))) := by
  intro f hf
  have hv : Measurable (fun ω => column (f ω)) := column_continuous.measurable.comp hf
  have hp := (hD.prodMk hB).prodMk hv
  have hy := graph_measurable hh _ hp (fun ω => F ω (column (f ω)))
    (fun ω => hF ω (column (f ω)))
  exact row_continuous.measurable.comp hy

#print axioms XuGap.MovingObserver.column_continuous
#print axioms XuGap.MovingObserver.row_continuous
#print axioms XuGap.MovingObserver.extended_continuous
#print axioms XuGap.MovingObserver.extended_admitted
#print axioms XuGap.MovingObserver.column_history

end XuGap.MovingObserver
