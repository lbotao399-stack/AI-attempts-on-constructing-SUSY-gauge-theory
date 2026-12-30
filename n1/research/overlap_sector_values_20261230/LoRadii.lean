import LoVertical

/-!
# Real and imaginary derivatives of a holomorphic test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzReflect
variable {T : Theory} {V : ℂ → T.H} {v : T.H} {r : ℝ}

theorem axes (p : 0 < r) (d : DifferentiableOn ℂ V (Metric.ball 0 r))
    (u : ∀ t : ℝ, |t| < r → V (it t) = T.U.lor (boost t) v) :
    HasDerivAt (fun s : ℝ => V s) (deriv V 0) 0 ∧
      HasDerivAt (fun s : ℝ => T.U.lor (boost s) v) (-Complex.I • deriv V 0) 0 := by
  have h : HasDerivAt V (deriv V 0) 0 :=
    (d.differentiableAt (Metric.ball_mem_nhds _ p)).hasDerivAt
  have o : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 0 :=
    (hasDerivAt_id' ((0:ℝ):ℂ)).comp_ofReal
  have e : HasDerivAt it (-Complex.I) 0 := by
    rw [show -Complex.I = -(1:ℂ) * Complex.I by simp]
    exact o.neg.mul_const Complex.I
  constructor
  · have h' : HasDerivAt V (deriv V 0) ((0:ℝ):ℂ) := by simpa using h
    simpa only [one_smul,Function.comp_def] using h'.scomp 0 o
  · have h' : HasDerivAt V (deriv V 0) (it 0) := by simpa [it] using h
    apply (h'.scomp 0 e).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) p] with s hs
    exact (u s (by simpa [Metric.mem_ball,Real.dist_eq] using hs)).symm

#print axioms LorentzReflect.axes
end LorentzReflect
