import XuGap.AverageOperator
import XuGap.ApartRegions

/-!
# Localization of the time average

The commutation relation passes through the strong integral
for every bounded member of the commutant and for the grading.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

open Metric

theorem shift_ball (x : Momentum) {r : ℝ} :
    translated x (closedBall 0 r) = closedBall x r := by
  ext y
  change y-x ∈ closedBall (0:Momentum) r ↔ _
  rw [mem_closedBall,mem_closedBall,dist_zero_right,dist_eq_norm]

theorem enlarge_ball {x z : Momentum} {r R : ℝ} (h : r + ‖z‖ ≤ R) :
    translated z (closedBall x r) ⊆ closedBall x R := by
  intro v hv
  change v-z ∈ closedBall x r at hv
  rw [mem_closedBall,dist_eq_norm] at hv ⊢
  refine le_trans ?_ h
  calc
    ‖v-x‖ = ‖(v-z-x)+z‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hv _)

variable {r : ℝ} {A : H →L[ℂ] H}

theorem ContinuumSector.average_local (hr : 0 < r) (h : EvenAt X.fields (localCone r) A)
    (f : ShortSeed (1/16)) :
    EvenAt X.fields (closedBall 0 (2*r)) (S.average r A f.f) := by
  have hl : EvenAt X.fields (closedBall 0 r) A :=
    h.mono (fun y hy => mem_closedBall_zero_iff.mpr ((split_norm y).trans hy))
  intro p hp v
  rw [S.average_apply,S.average_apply,← p.2.integral_comp_comm (S.average_int r A _ v)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  by_cases hz : f.f t = 0
  · rw [hz,zero_smul,zero_smul]
  have ht := f.support (show t ∈ Function.support ⇑f.f from hz)
  rw [mem_closedBall,dist_zero_right] at ht
  have hc : r + ‖(t*r) • axis 0‖ ≤ 2*r := by
    rw [norm_smul,time_axis_norm,mul_one,norm_mul,Real.norm_of_nonneg hr.le]
    nlinarith
  exact congrArg (f.f t • ·) (((X.even_shift _ hl).mono (enlarge_ball hc)) p hp v)

#print axioms XuGap.shift_ball
#print axioms XuGap.enlarge_ball
#print axioms XuGap.ContinuumSector.average_local

end XuGap
