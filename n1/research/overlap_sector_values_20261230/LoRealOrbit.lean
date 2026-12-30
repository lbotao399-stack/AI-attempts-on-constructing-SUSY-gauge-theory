import LoVertical
import LoOrbit

/-!
# Any interior vector of a holomorphic test has a globally real analytic boost orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzFirst
namespace LorentzReflect
variable {T : Theory} {V : ℂ → T.H} {v : T.H} {r : ℝ}

theorem orbit (p : 0 < r) (d : DifferentiableOn ℂ V (Metric.ball 0 r))
    (u : ∀ t : ℝ, |t| < r → V (it t) = T.U.lor (boost t) v)
    {z : ℂ} (hz : ‖z‖ < r/2) :
    AnalyticOnNhd ℝ (fun s => T.U.lor (boost s) (V z)) univ := by
  intro y _
  let L := (T.U.lor (boost y)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have a : AnalyticAt ℝ V z := (d.analyticOnNhd Metric.isOpen_ball z (by
    rw [Metric.mem_ball,dist_zero_right];linarith)).restrictScalars
  have b : AnalyticAt ℝ (fun x : ℝ => it (x-y) + z) y := by
    have c : AnalyticAt ℝ (fun x : ℝ => ((x-y:ℝ):ℂ)) y :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    exact (c.neg.mul analyticAt_const).add analyticAt_const
  have e := a.comp_of_eq b (by simp [it])
  apply ((L.analyticAt _).comp e).congr
  filter_upwards [Metric.ball_mem_nhds y (half_pos p)] with x hx
  rw [Metric.mem_ball,Real.dist_eq] at hx
  change T.U.lor (boost y) (V (it (x-y) + z)) = T.U.lor (boost x) (V z)
  rw [vertical p d u _ hx hz]
  change (T.U.lor (boost y) * T.U.lor (boost (x-y))) (V z) = _
  rw [← map_mul,← boost_add,add_sub_cancel]

theorem at_zero (p : 0 < r) (u : ∀ t : ℝ, |t| < r → V (it t) = T.U.lor (boost t) v) :
    V 0 = v := by
  simpa [it,boost_zero] using u 0 (by simpa using p)

#print axioms LorentzReflect.orbit
#print axioms LorentzReflect.at_zero
end LorentzReflect
