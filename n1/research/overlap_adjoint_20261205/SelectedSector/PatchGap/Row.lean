import PatchGap.Differential

/-! Bundle the true derivative as a continuous real linear operator in the path tangents. This keeps the estimate independent of the number of fine links in the torus. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]
variable {T I : Type} [Fintype T] [Fintype I]
variable (b : Bond S T I)

def Bond.row (c : Fin 3) (p : Input S T I) : Input S T I →L[ℝ] ℝ :=
  (squared (b.mean p))⁻¹ • (coord c).comp
    (((ContinuousLinearMap.mul ℝ Mat2).flip (adj (b.mean p))).comp (fderiv ℝ b.mean p))

theorem Bond.row_apply (c : Fin 3) (p d : Input S T I) : b.row c p d = b.read p d c := by
  change (squared (b.mean p))⁻¹ * coord c (fderiv ℝ b.mean p d * star (b.mean p)) = _
  rw [read,velocity,div_eq_inv_mul]


def regularRow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E →L[ℝ] ℝ) (p : E) := ContDiffAt ℝ ∞ f p

theorem smooth_operator {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (df : ContDiff ℝ ∞ f)
    (m : F →L[ℝ] F →L[ℝ] F) (a : F →L[ℝ] F) (u : F →L[ℝ] ℝ) (s : E → ℝ)
    (ds : ContDiff ℝ ∞ s) {x : E} (nz : 0 < s x) :
    regularRow (fun p => (s p)⁻¹ • u.comp ((m (a (f p))).comp (fderiv ℝ f p))) x := by
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := df.fderiv_right (by simp)
  have j : ContDiff ℝ ∞ (fun v => m (a (f v))) := m.contDiff.comp (a.contDiff.comp df)
  have k := (contDiff_const (c := u)).clm_comp (j.clm_comp d)
  exact (ds.contDiffAt.inv nz.ne').smul k.contDiffAt

theorem Bond.row_smooth (c : Fin 3) {p : Input S T I} (h : 0 < squared (b.mean p)) :
    regularRow (b.row c) p :=
  smooth_operator (E := Input S T I) (F := Mat2) b.mean b.smooth_mean
    (ContinuousLinearMap.mul ℝ Mat2).flip adj (coord c) (fun v => squared (b.mean v))
    ((smooth_squared.of_le le_top).comp b.smooth_mean) h

theorem Bond.row_zero (c : Fin 3) : regularRow (b.row c) 0 :=
  b.row_smooth c (by rw [mean_origin,squared_one];norm_num)

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Bond.row
#print axioms XuGap.PatchGap.Bond.row_apply
#print axioms XuGap.PatchGap.regularRow
#print axioms XuGap.PatchGap.smooth_operator
#print axioms XuGap.PatchGap.Bond.row_smooth
#print axioms XuGap.PatchGap.Bond.row_zero
