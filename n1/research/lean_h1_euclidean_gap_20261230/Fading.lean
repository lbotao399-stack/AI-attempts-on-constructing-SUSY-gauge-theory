import UniformOrbit

/-!
# A closed subspace of vanishing matrix entries
-/
noncomputable section
open Filter Topology TopologicalSpace
open scoped InnerProductSpace
namespace XuGap
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) (l : Filter I) (x : I → FourMomentum) (v : H)

def JointSpectrum.fading : Submodule ℂ H where
  carrier := { w | Tendsto (fun i => ⟪v,S.U (x i) w⟫_ℂ) l (𝓝 0) }
  zero_mem' := by
    simp
    exact tendsto_const_nhds
  add_mem' := by
    intro w y hw hy
    simp only [Set.mem_setOf_eq,map_add,inner_add_right] at *
    simpa only [zero_add] using hw.add hy
  smul_mem' := by
    intro c w hw
    simp only [Set.mem_setOf_eq,map_smul,inner_smul_right] at *
    simpa only [mul_zero] using hw.const_mul c

theorem JointSpectrum.fading_closed :
    (S.fading l x v).topologicalClosure ≤ S.fading l x v := by
  intro w hw
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hv : 0 < ‖v‖ + 1 := by positivity
  obtain ⟨w',hw',h⟩ := Metric.mem_closure_iff.mp
    (show w ∈ closure (S.fading l x v : Set H) from hw) (ε/2/(‖v‖+1)) (by positivity)
  have h' : Tendsto (fun i => ⟪v,S.U (x i) w'⟫_ℂ) l (𝓝 0) := hw'
  filter_upwards [Metric.tendsto_nhds.mp h' (ε/2) (by positivity)] with i hi
  have hb := S.entry_dist v w v w' (x i)
  rw [dist_self,zero_mul,zero_add] at hb
  have small := (lt_div_iff₀ hv).mp h
  have hd := dist_nonneg (x := w) (y := w')
  exact (dist_triangle _ _ _).trans_lt (by nlinarith)

#print axioms XuGap.JointSpectrum.fading
#print axioms XuGap.JointSpectrum.fading_closed
end XuGap
