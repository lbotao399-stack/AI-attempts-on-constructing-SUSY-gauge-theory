import TargetMagneticSupport.Mass

/-! Open neighbourhood in the full product of fine Haar measures, without conditioning on the gauge orbit. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open TargetVacuumContinuation
variable {N : ℕ+} {c : SU2 → ℝ}

theorem nearby (N : ℕ+) (hc : IsCutoff c) :
    ContinuousAt (amplitude (N := N) true c) (sample N) := by
  have u := (fixed_cont (N := N*2) true hc).continuousAt (x := sample N)
  apply u.mul
  have m : {U : GaugeField (N*2) | Regular (fermionLinks U)} ∈ 𝓝 (sample N) := by
    filter_upwards [u.eventually (lt_mem_nhds (allowed N hc))] with U n
    exact regular true hc (ne_of_gt n)
  exact ((ratio_cont (N := N) true).comp links_continuous.continuousOn
    (fun _ h' => h')).continuousAt m

theorem neighbourhood (N : ℕ+) (hc : IsCutoff c) :
    Function.support (amplitude (N := N) true c) ∈ 𝓝 (sample N) := by
  have a : 0 < amplitude true c (sample N) := mul_pos (allowed N hc) (ratio_pos N hc)
  filter_upwards [(nearby N hc).eventually (lt_mem_nhds a)] with U n
  exact ne_of_gt n

theorem support_pos (N : ℕ+) (hc : IsCutoff c) :
    0 < gaugeMeasure (N*2) (Function.support (amplitude (N := N) true c)) :=
  Measure.measure_pos_of_mem_nhds _ (neighbourhood N hc)

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.nearby
#print axioms TargetMagneticSupport.neighbourhood
#print axioms TargetMagneticSupport.support_pos
