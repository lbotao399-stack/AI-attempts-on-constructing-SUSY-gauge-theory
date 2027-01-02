import Su2Construction.CollarTerms

/-! Pass through the fixed inner Haar integral before differentiating the
outer measure. This uses the actual smooth bump on both sides of the seam. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Measured

theorem hit_bump {A : ℝ → Mat2} {d : ℝ}
    (h : HasDerivAt (fun t => traceReal (A t)) d 0) :
    HasDerivAt (fun t => cutoffBump (A t)) (bumpHit (A 0) d) 0 := by
  have hglue (x : ℝ) :
      HasDerivAt expNegInvGlue ((x⁻¹)^2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have hd := (((h.const_sub 2).const_mul ((240:ℝ)^2)).const_sub 1)
  have he := (hglue _).comp 0 hd
  simp only [Function.comp_def,mul_neg,neg_neg] at he
  simp only [bumpHit,glue_bump]
  split
  · exact he
  · rename_i hz
    rw [expNegInvGlue.zero_of_nonpos (not_lt.mp hz),mul_zero,zero_mul] at he
    exact he

variable {n : ℕ} (R : LinkRotation n)
    (u : Config n → Mat2) (hu : ∀ V, Along R.flow u V) (U : Config n)
include hu

theorem hit_collar :
    HasDerivAt (fun t => collar (u (R.flow.move t U))) (collarHit R u U) 0 := by
  let f := fun p : Config n × SU2 =>
    cutoffBump (fundamental p.2) * cutoffBump (star (u p.1) * fundamental p.2)
  let T := R.flow.extend SU2
  let d := velocity T f
  have hal (p : Config n × SU2) : Along T f p := by
    have k : Along T (fun q => fundamental q.2) p := along_second fundamental_continuous _
    have l : Along T (fun q => u q.1) p := (hu p.1).first
    exact k.bump.times (l.adjoint.times k).bump
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun p => (hal p).1
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun p => (hal p).2.1
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hd.norm.continuousOn
  have hc (s : ℝ) : Continuous (fun v => f (R.flow.move s U,v)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hdc : Continuous (fun v => d (R.flow.move 0 U,v)) :=
    hd.comp (continuous_const.prodMk continuous_id)
  have hi := (hc 0).integrable_of_hasCompactSupport (μ := gaugeHaar)
    (HasCompactSupport.of_compactSpace _)
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s v => f (R.flow.move s U,v)) (F' := fun s v => d (R.flow.move s U,v))
    (x₀ := (0 : ℝ)) (bound := fun _ => C) (μ := gaugeHaar) zero_lt_one
    (.of_forall fun s => (hc s).aestronglyMeasurable) hi hdc.aestronglyMeasurable
    (.of_forall fun v s _ => hC ⟨(R.flow.move s U,v),Set.mem_univ _,rfl⟩)
    (integrable_const _) (.of_forall fun v s _ => along_time hal s (U,v))).2
  have he : (∫ v, d (R.flow.move 0 U,v) ∂gaugeHaar) = collarHit R u U := by
    rw [R.flow.zero]
    apply integral_congr_ae
    filter_upwards with v
    have htr := ((hu U).adjoint.times (along_const (fundamental v))).trace.at_zero
    have hv := (hit_bump (A := fun t => star (u (R.flow.move t U)) * fundamental v) htr).const_mul
      (cutoffBump (fundamental v))
    simp only [R.flow.zero] at hv
    exact (hal (U,v)).at_zero.unique hv
  rw [he] at hh
  exact hh

theorem hit_weight (β : ℝ) :
    HasDerivAt (fun t => plaquetteWeight β (u (R.flow.move t U))) (weightHit R β u U) 0 := by
  have h := (((hu U).trace.at_zero.const_mul (β/2)).exp).mul (hit_collar R u hu U)
  simp only [R.flow.zero] at h
  exact h

end XuGap.Su2Construction
end
