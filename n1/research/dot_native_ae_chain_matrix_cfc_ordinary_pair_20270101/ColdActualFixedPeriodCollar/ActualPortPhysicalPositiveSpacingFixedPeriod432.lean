import ActualPortPhysicalPositiveSpacingCollar432
/-! Fixed-period version of the actual doubled native positive square
collar (the Step05 limit keeps d fixed). The strict physical half margin
is essential; no fitted trajectory or continuum convergence asserted. -/
namespace Paper
open YM YM.Lattice Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 500000
theorem actualPortPhysicalPositiveSpacingFixedPeriod432 {ι:Type*}(l:Filter ι)
    (a:ι→ℝ)(N:ι→ℕ+)(d T:ℝ)(hT:2*T<d)
    (ha:Tendsto a l (𝓝 0))(hapos:∀ᶠ n in l,0<a n)
    (hvol:Tendsto (fun n=>a n*(N n).val) l (𝓝 d)):
    ∀ᶠ n in l,∀(x:Site (N n))(i:Axis),
      0<(x i).valMinAbs→a n*(x i).valMinAbs≤T→
      0<((YM.CF.Cube.node x) i).val∧((YM.CF.Cube.node x) i).val+2<(N n).val:=by
  have h1:∀ᶠ n in l,a n<(d-2*T)/8:=ha.eventually (gt_mem_nhds (by linarith))
  have h2:∀ᶠ n in l,(d+2*T)/2<a n*(N n).val:=hvol.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hapos,h1,h2] with n hn hn1 hv
  intro x i hx ht
  exact actualPortPhysicalPositiveSpacingCollar432 (N n) (a n) T hn (by linarith) x i hx ht
end
end Paper
#print axioms Paper.actualPortPhysicalPositiveSpacingFixedPeriod432
