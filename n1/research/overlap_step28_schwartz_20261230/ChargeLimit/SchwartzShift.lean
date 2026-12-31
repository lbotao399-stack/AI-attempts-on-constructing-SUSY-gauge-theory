import ChargeLimit.AffineFamily
import ChargeLimit.ShiftDerivative

/-! Strong derivatives of translated Schwartz tests under any Banach
space valued continuous linear map. No support condition. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Physical

lemma shift_continuous (f : Test) : Continuous fun a : X => shiftBy a f :=
  affine_continuous id (fun _ => ContinuousLinearMap.id ℝ X)
    (fun _ => ContinuousLinearMap.id ℝ X) continuous_id continuous_const continuous_const
    (fun _ _ => rfl) f _ (fun _ _ => rfl)

lemma forward_continuous (f : Test) (μ : Fin 4) : Continuous (forward f μ) :=
  (shift_continuous f).comp (continuous_id.smul continuous_const)

theorem forward_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : Test →L[ℂ] F) (f : Test) (μ : Fin 4) :
    HasDerivAt (fun t => L (forward f μ t)) (-(L (partialTest f μ))) 0 := by
  let G := forward (partialTest f μ) μ
  have hc : Continuous G := forward_continuous _ _
  have hl := L.continuous.comp hc
  have hd := intervalIntegral.integral_hasDerivAt_right (hl.intervalIntegrable 0 0)
    (hl.stronglyMeasurableAtFilter _ _) hl.continuousAt
  have he (t : ℝ) : L (forward f μ t) = L f - ∫ s in (0:ℝ)..t, L (G s) := by
    rw [apply_interval G hc _ _ _ (forward_integral f μ t) L,map_sub,sub_sub_cancel]
  simp_rw [he]
  simpa only [Function.comp_apply,G,forward_zero] using hd.const_sub (L f)

end ChargeLimit.Physical
