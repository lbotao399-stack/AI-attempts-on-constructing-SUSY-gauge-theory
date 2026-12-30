import SectorRunning.Scale

/-! The sector means are allowed to depend on the sector. Their normalized rank-one term vanishes. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open Complex
variable {r : ℝ}

theorem normalized_const {d : ℕ → ℝ} (h : Tendsto d atTop (𝓝[>] 0)) (A : Mat) :
    Tendsto (fun n => normalize (d n) A) atTop (𝓝 0) := by
  change Tendsto (fun n p q => normalize (d n) A p q) atTop (𝓝 fun p q => (0:Mat) p q)
  refine tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q => ?_
  simpa only [normalize_apply,zero_mul,Matrix.zero_apply] using
    ((factor_zero h p).mul (factor_zero h q)).mul_const (A p q)

theorem subtract_limit {d : ℕ → ℝ} (h : Tendsto d atTop (𝓝[>] 0))
    {A : ℕ → Mat} {M : Mat} (ha : Tendsto (fun n => normalize (d n) (A n)) atTop (𝓝 M))
    (B : Mat) : Tendsto (fun n => normalize (d n) (A n - B)) atTop (𝓝 M) := by
  simpa only [normalize, Matrix.mul_sub, Matrix.sub_mul,smul_sub,sub_zero]
    using ha.sub (normalized_const h B)

#print axioms SectorRunning.normalized_const
#print axioms SectorRunning.subtract_limit

end SectorRunning
end
