import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Fixed original physical scheduled phase denominator cap. The
literal integral of exp(c t) cannot vanish for |c|≤6<2π. Its
inverse norm is continuous on that compact disk, giving one fixed
D before history/period/L. This pays actual hDen, not a new fit. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Set Filter Topology
open scoped Interval BigOperators
noncomputable section
def actualOldNativePhaseIntegral432(c:ℂ):ℂ:=
  ∫t in (0:ℝ)..1,Complex.exp (c*(t:ℂ))
theorem actualOldNativePhaseIntegralNonzero432(c:ℂ)(hc:‖c‖≤6):
    actualOldNativePhaseIntegral432 c≠0:=by
  by_cases hzero:c=0
  · subst c
    simp [actualOldNativePhaseIntegral432]
  · intro h
    unfold actualOldNativePhaseIntegral432 at h
    rw [integral_exp_mul_complex hzero] at h
    simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,div_eq_zero_iff,hzero,
      or_false,sub_eq_zero] at h
    obtain ⟨k,hk⟩:=Complex.exp_eq_one_iff.mp h
    have hk0:k≠0:=by
      intro he
      apply hzero
      rw [hk,he,Int.cast_zero,zero_mul]
    have hkpos:0 < |k|:=abs_pos.mpr hk0
    have hk1:1≤|k|:=by simpa only [zero_add] using (Int.add_one_le_iff.mpr hkpos)
    have hk1':(1:ℝ)≤|(k:ℝ)|:=by exact_mod_cast hk1
    have hnorm:‖c‖=|(k:ℝ)| *(2*Real.pi):=by
      simp [hk,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    rw [hnorm] at hc
    have hπ:=Real.pi_gt_three
    have hlow:=mul_le_mul_of_nonneg_right hk1' (show 0≤2*Real.pi by positivity)
    rw [one_mul] at hlow
    linarith only [hc,hlow,hπ]
theorem actualOldNativePhaseIntegralContinuous432:Continuous actualOldNativePhaseIntegral432:=by
  have h:Continuous (fun p:ℂ×ℝ=>Complex.exp (p.1*(p.2:ℂ))):=by fun_prop
  unfold actualOldNativePhaseIntegral432
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),←integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous (f:=fun (c:ℂ) (t:ℝ)=>Complex.exp (c*(t:ℂ)))
    h isCompact_Icc
theorem actualOldNativeScheduledPhaseDenominator432:
    ∃D:ℝ,0≤D∧∀ε:ℤ,ε=1∨ε= -1→∀a:Fin 4,∀p:Fin 4→ℂ,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D:=by
  let S:=Metric.closedBall (0:ℂ) 6
  have hS:IsCompact S:=isCompact_closedBall _ _
  have hc:ContinuousOn (fun c:ℂ=>(actualOldNativePhaseIntegral432 c)⁻¹) S:=
    actualOldNativePhaseIntegralContinuous432.continuousOn.inv₀ (fun c hc=>actualOldNativePhaseIntegralNonzero432 c
      (by simpa [S,Metric.mem_closedBall,dist_zero_right] using hc))
  obtain ⟨D,hD⟩:=hS.bddAbove_image hc.norm
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro ε hε a p hp
  have hεI:‖(ε:ℂ)*Complex.I‖=1:=by rcases hε with rfl|rfl <;> simp
  let c:ℂ:=(ε:ℂ)*Complex.I*p a
  have hcn:‖c‖≤6:=by
    dsimp [c]
    rw [norm_mul,hεI,one_mul]
    exact (norm_le_pi_norm p a).trans hp
  have hmem:c∈S:=by simpa [S,Metric.mem_closedBall,dist_zero_right] using hcn
  have hb:‖(actualOldNativePhaseIntegral432 c)⁻¹‖≤D:=hD (mem_image_of_mem _ hmem)
  have he:(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))=
      actualOldNativePhaseIntegral432 c:=by
    unfold actualOldNativePhaseIntegral432
    congr 1
    funext t
    congr 1
    dsimp [c]
    ring
  rw [he,norm_inv,norm_mul,hεI,one_mul,←norm_inv]
  exact hb.trans (le_max_left _ _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhaseIntegralNonzero432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhaseIntegralContinuous432
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledPhaseDenominator432
