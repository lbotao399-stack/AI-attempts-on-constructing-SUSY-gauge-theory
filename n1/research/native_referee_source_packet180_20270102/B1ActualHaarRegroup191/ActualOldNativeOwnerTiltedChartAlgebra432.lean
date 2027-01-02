import Mathlib.Tactic
/-! Exact algebraic chart reentry; no new source, measure, chart, or fit. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {J:Type}[Fintype J]
theorem actualOldNativeOwnerTiltedChartAlgebra432(p base owner tail d bare obs:ℂ)(h:J→ℝ)(chart:Prop)[Decidable chart]
    (hInside:chart → p*(d*(∏e:J,(h e:ℂ))*bare)=base*owner*tail)
    (hOutside:¬chart → owner=0):
    p*(d*(if chart then (∏e:J,h e) • (bare*obs) else 0))=base*owner*tail*obs:=by
  by_cases hc:chart
  · rw [if_pos hc,Complex.real_smul]
    push_cast
    calc
      _=(p*(d*(∏e:J,(h e:ℂ))*bare))*obs:=by ring
      _=_:=by rw [hInside hc]
  · simp [hc,hOutside hc]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerTiltedChartAlgebra432
