import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A positive lower norm bound for a continuous family of
injective finite-cell linear reads on a compact Bloch parameter
space. No large-period compactness or spectral parameter chosen
depending on a finite mesh occurs. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {P E F:Type}[TopologicalSpace P][CompactSpace P][Nonempty P]
  [NormedAddCommGroup E][NormedSpace ℝ E][ProperSpace E]
  [NormedAddCommGroup F][NormedSpace ℝ F]

theorem rawTopNativeCompactFamilyFloor432(C:P→E→ₗ[ℝ]F)
    (hC:Continuous (fun pv:P×E=>C pv.1 pv.2))
    (hKer:∀p v,C p v=0→v=0)
    (hUnit:∃v:E,‖v‖=1):
    ∃δ:ℝ,0<δ∧∀p v,δ*‖v‖≤‖C p v‖:=by
  let S:Set (P×E):=Set.univ×ˢMetric.sphere 0 1
  have hS:IsCompact S:=isCompact_univ.prod (isCompact_sphere _ _)
  obtain ⟨v0,hv0⟩:=hUnit
  let p0:P:=Classical.choice inferInstance
  have hSne:S.Nonempty:=⟨(p0,v0),Set.mem_univ _,by simpa [Metric.mem_sphere,dist_zero_right]⟩
  let f:=fun pv:P×E=>‖C pv.1 pv.2‖
  obtain ⟨w,hw,hmin⟩:=hS.exists_isMinOn hSne hC.norm.continuousOn
  have hw1:‖w.2‖=1:=by simpa [S,Metric.mem_sphere,dist_zero_right] using hw.2
  have hδ:0<f w:=by
    apply norm_pos_iff.mpr
    intro hz
    have hh:=hKer w.1 w.2 hz
    rw [hh,norm_zero] at hw1
    norm_num at hw1
  refine ⟨f w,hδ,?_⟩
  intro p v
  by_cases hz:v=0
  · simp [hz]
  · have hv:0<‖v‖:=norm_pos_iff.mpr hz
    let v1:=‖v‖⁻¹ • v
    have h1:‖v1‖=1:=by
      unfold v1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
    have hv1:(p,v1)∈S:=⟨Set.mem_univ _,by simpa [Metric.mem_sphere,dist_zero_right]⟩
    have hle:f w≤f (p,v1):=hmin hv1
    unfold f v1 at hle
    simp only [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv)] at hle
    rw [←div_eq_inv_mul] at hle
    exact (le_div_iff₀ hv).mp hle

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCompactFamilyFloor432
