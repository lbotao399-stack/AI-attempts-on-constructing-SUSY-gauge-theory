import SelectedSector.FaceSeries
import XuGap.ActualU1GaugeContinuityU01

/-! The real trace of U* V is the Gram form of the real and
imaginary fundamental matrix entries. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

def tracePair (u : C(X, SU2)) : C(X × X, ℝ) :=
  ⟨fun p => traceReal (star (fundamental (u p.1))*fundamental (u p.2)),
    traceReal_continuous.comp (((fundamental_continuous.comp (u.continuous.comp continuous_fst)).matrix_conjTranspose).mul
      (fundamental_continuous.comp (u.continuous.comp continuous_snd)))⟩

omit [CompactSpace X] in
theorem trace_gram (u : C(X, SU2)) : tracePair u ∈ faceSquares X := by
  let v (i j : Fin 2) : C(X, ℂ) :=
    ⟨fun x => fundamental (u x) j i,
      (continuous_apply i).comp ((continuous_apply j).comp (fundamental_continuous.comp u.continuous))⟩
  let field (q : Fin 2 × Fin 2 × Fin 2) : C(X, ℝ) :=
    if q.2.2 = 0 then
      ⟨fun x => (v q.1 q.2.1 x).re,by fun_prop⟩
    else
      ⟨fun x => (v q.1 q.2.1 x).im,by fun_prop⟩
  refine ⟨Fin 2 × Fin 2 × Fin 2,inferInstance,field,fun x y => ?_⟩
  simp [tracePair,traceReal,Matrix.trace,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Fintype.sum_prod_type,Fin.sum_univ_two,field,v,Complex.mul_re]

theorem wilson_gram (u : C(X, SU2)) {β : ℝ} (h : 0 ≤ β) :
    NormedSpace.exp ℝ ((β/2) • tracePair u) ∈ closure (faceSquares X) :=
  face_exp (face_smul (by positivity) (subset_closure (trace_gram u)))

#print axioms XuGap.SelectedSector.tracePair
#print axioms XuGap.SelectedSector.trace_gram
#print axioms XuGap.SelectedSector.wilson_gram
end XuGap.SelectedSector
