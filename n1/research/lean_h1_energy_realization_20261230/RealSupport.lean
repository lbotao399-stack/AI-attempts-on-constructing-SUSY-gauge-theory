import RealProjection

/-!
# Vector support and orthogonality from energy null sets
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward XuGap Energy
variable {T : Theory}

theorem finite (b : Base T) (x : T.H) : IsFiniteMeasure (marginal b x) :=
  (represents b x).1

theorem proj_zero (b : Base T) {s : Set ℝ} (m : MeasurableSet s) {x : T.H}
    (e : marginal b x s = 0) : proj b s x = 0 := by
  have n := window_norm b s m x
  rw [e, ENNReal.toReal_zero] at n
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp n)

theorem proj_fix (b : Base T) {s : Set ℝ} (m : MeasurableSet s) {x : T.H}
    (e : marginal b x sᶜ = 0) : proj b s x = x := by
  have p : window sᶜ = fun q => 1 - window s q := by
    funext q
    by_cases h : q.1 ∈ s <;> simp [window,h]
  have c : BoundedSymbol (fun _ => 1) := ⟨measurable_const,1,by simp⟩
  have a := proj_zero b m.compl e
  rw [proj,p,b.J.sub c (window_bounded m), b.J.one,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,sub_eq_zero] at a
  exact a.symm

#print axioms GoT.Realization.finite
#print axioms GoT.Realization.proj_zero
#print axioms GoT.Realization.proj_fix
end GoT.Realization
