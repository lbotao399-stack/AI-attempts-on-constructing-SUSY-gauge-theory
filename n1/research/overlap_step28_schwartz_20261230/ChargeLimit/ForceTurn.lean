import ChargeLimit.ForceContinuous

/-! Read the trace derivative by a quarter turn to control the complex
force continuously, without a logarithmic derivative of the cutoff. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

lemma turn_continuous (r : Bool) (e : Edge N) (a : Fin 3) (t : ℝ) :
    Continuous (Equation.turn r e a t) := by
  have h : Continuous (turnLink e a t) := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = e
    · simp only [turnLink,hj,Function.update_self]
      exact continuous_const.mul (continuous_apply _)
    simp only [turnLink,Function.update_of_ne hj]
    exact continuous_apply _
  exact (Equation.mirror_cont r).comp (h.comp (Equation.mirror_cont r))

lemma trace_cont (p : Face N) :
    Continuous (fun U => tr (loop p U)) :=
  Complex.continuous_re.comp (Continuous.matrix_trace
    (continuous_subtype_val.comp (plaquette_continuous _ _ _)))

lemma velocity (h : p ∈ incident e) (r : Bool) (a : Fin 3) :
    Continuous (fun U => slope (path r e a U p)) := by
  have hh (U) : tr (loop p (Equation.turn r e a (Real.pi/2) U)) =
      slope (path r e a U p) := by
    simpa only [wave,Real.cos_pi_div_two,Real.sin_pi_div_two,zero_mul,one_mul,zero_add]
      using! congrFun (moves h r a U).sinusoid.2 (Real.pi/2)
  simp_rw [← hh]
  exact (trace_cont p).comp (turn_continuous r e a _)

lemma bracket_cont (hc : IsCutoff c) (h : p ∈ incident e) (r : Bool)
    (a : Fin 3) (z : ℂ) :
    Continuous fun U => bracket z c (path r e a U p) := by
  obtain ⟨K⟩ := collar hc
  have h' := (contDiff_infty_iff_deriv.mp K.smooth).2.continuous
  have hd (U) : dc c (path r e a U p) =
      _root_.deriv K.k (tr (loop p U)) * slope (path r e a U p) := by
    rw [dc,(K.ds (moves h r a U) 0).deriv,Collar.speed,Orbit.start,path_zero]
  simp only [bracket,path_zero,hd]
  have hv := velocity h r a
  have hc' := Complex.continuous_ofReal
  exact ((continuous_const.mul (hc'.comp hv)).mul (hc'.comp (cut_cont hc p))).add
    (hc'.comp ((h'.comp (trace_cont p)).mul hv))

theorem force_cont (hc : IsCutoff c) (r : Bool) (e : Edge (N*2)) (a : Fin 3)
    (z : ℂ) : Continuous (force r e a z c) := by
  unfold force
  refine continuous_finsetSum _ fun p hp => ?_
  simp only [hit]
  exact (spare_cont hc z p).mul (bracket_cont hc hp r a z)

end ChargeLimit.Force
