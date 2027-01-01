import ActualPortPhysicalPositiveSpacingCollar432
/-! The actual doubled square collar holds eventually for a genuine
positive physical time window whenever the lattice spacing goes to zero
and physical period goes to infinity. This only converts support and
does not assert convergence or a fitted history. -/
namespace Paper
open YM YM.Lattice Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 500000
theorem actualPortPhysicalPositiveSpacingEventually432 {ι:Type*}(l:Filter ι)
    (a:ι→ℝ)(N:ι→ℕ+)(T:ℝ)
    (ha:Tendsto a l (𝓝 0))(hapos:∀ᶠ n in l,0<a n)
    (hvol:Tendsto (fun n=>a n*(N n).val) l atTop):
    ∀ᶠ n in l,∀(x:Site (N n))(i:Axis),
      0<(x i).valMinAbs→a n*(x i).valMinAbs≤T→
      0<((YM.CF.Cube.node x) i).val∧((YM.CF.Cube.node x) i).val+2<(N n).val:=by
  have h1:∀ᶠ n in l,a n<1:=ha.eventually (gt_mem_nhds (by norm_num))
  have h2:∀ᶠ n in l,2*T+3<a n*(N n).val:=(tendsto_atTop.1 hvol (2*T+4)).mono (fun n hn=>by linarith)
  filter_upwards [hapos,h1,h2] with n hn hn1 hv
  intro x i hx ht
  exact actualPortPhysicalPositiveSpacingCollar432 (N n) (a n) T hn (by linarith) x i hx ht
end
end Paper
#print axioms Paper.actualPortPhysicalPositiveSpacingEventually432
