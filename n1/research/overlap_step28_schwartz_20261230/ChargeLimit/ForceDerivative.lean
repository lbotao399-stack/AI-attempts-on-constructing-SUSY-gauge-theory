import ChargeLimit.ForceProduct

/-! Product rule on exactly the incident factors. Specialization in either
orientation recovers the undivided coefficient of the article weight. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

lemma filter (e : Edge (N*2)) :
    (faces N).filter (fun p => p ∈ incident e) = incident e := by
  ext p
  exact Finset.mem_filter.trans ⟨fun h => h.2,fun h => ⟨on_face h,h⟩⟩

theorem derivative (hc : IsCutoff c) (r : Bool) (e : Edge (N*2)) (a : Fin 3)
    (z : ℂ) (U : GaugeField (N*2)) :
    HasDerivAt (fun t => density z c (Equation.turn r e a t U)) (force r e a z c U) 0 := by
  have h := HasDerivAt.fun_finsetProd (u:=faces N)
    (f:=fun p t => atom z c (path r e a U p t))
    (f':=fun p => if p ∈ incident e then strike z c (path r e a U p) else 0)
    (fun p hp => local_deriv hc hp r e a z U)
  apply h.congr_deriv
  simp only [path_zero,smul_eq_mul,mul_ite,mul_zero,← Finset.sum_filter,filter,force,replacement]

theorem wilson (β : ℝ) (hc : IsCutoff c) (r : Bool) (l : Edge N) (a : Fin 3)
    (U : GaugeField (N*2)) :
    Equation.slopeWeight r (wilsonFamily N β hc) l a U =
      force r (Equation.spot r l) a β c U := by
  have h := derivative hc r (Equation.spot r l) a β U
  simp only [physical] at h
  exact (Equation.weight_deriv (w:=wilsonFamily N β hc) r l a (wilson_smooth β hc) U).unique h

theorem weighted_score (β : ℝ) (hc : IsCutoff c) (r : Bool) (l : Edge N) (a : Fin 3)
    (U : GaugeField (N*2)) :
    (wilsonWeight β c U : ℂ) * Equation.score r (wilsonFamily N β hc) l a U =
      ∑ p ∈ incident (Equation.spot r l), replacement r (Equation.spot r l) a β c U p :=
  (Equation.undivided (w:=wilsonFamily N β hc) r l a (wilson_smooth β hc) U).trans
    (wilson β hc r l a U)

end ChargeLimit.Force
