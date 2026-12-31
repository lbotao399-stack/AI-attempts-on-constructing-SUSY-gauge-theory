import ChargeLimit.ForceEnvelope

/-! The one-cutoff majorant is continuous on the full fine-link space,
including at all support boundaries. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

variable {p : Face N} {U : GaugeField (N*2)}

variable {c : SU2 → ℝ}

lemma exp_cont (z : ℂ) (p : Face N) :
    Continuous fun U => exponential z (loop p U) := by
  have q : Continuous (loop p) := plaquette_continuous _ _ _
  have ht : Continuous (fun U => tr (loop p U)) :=
    Complex.continuous_re.comp (Continuous.matrix_trace (continuous_subtype_val.comp q))
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ht))

lemma cut_cont (hc : IsCutoff c) (p : Face N) :
    Continuous fun U => c (loop p U) :=
  hc.continuous.comp (plaquette_continuous _ _ _)

lemma atom_cont (hc : IsCutoff c) (z : ℂ) (p : Face N) :
    Continuous fun U => atom z c (loop p U) :=
  (exp_cont z p).mul (Complex.continuous_ofReal.comp (cut_cont hc p))

lemma spare_cont (hc : IsCutoff c) (z : ℂ) (p : Face N) :
    Continuous fun U => spare z c U p :=
  (continuous_finsetProd _ fun q _ => atom_cont hc z q).mul (exp_cont z p)

theorem envelope_cont (hc : IsCutoff c) (e : Edge (N*2)) (z : ℂ) :
    Continuous (envelope e z c) :=
  continuous_finsetSum _ fun p _ => (spare_cont hc z p).norm

end ChargeLimit.Force
