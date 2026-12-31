import ChargeLimit.OperatorInterior

/-! Remove positive time from the integrated orbit identity.
The bounded heat operator is pulled outside the integral
before taking the limit. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
open Physical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t r : ℝ} {μ : Fin 4} {d : X}

namespace Nondegenerate
variable (h : Nondegenerate K)
include h

lemma heated (ht : 0 < t) (d : X) (r : ℝ) (u : E) :
    K.act (Heat.tick t) (h.edge (r • d) u) = K.move t (r • d) u := by
  simpa only [Flow.move_zero,zero_add] using h.product ht 0 (r • d) u

lemma velocity (d : X) (v : E) :
    Continuous (fun r : ℝ => I • h.edge (r • d) v) :=
  ((h.continuous v).comp (continuous_id.smul continuous_const)).const_smul I

lemma integrated {u v : E} (ht : 0 < t)
    (hD : K.rate t d u = I • K.act (Heat.tick t) v) (r : ℝ) :
    K.act (Heat.tick t) (∫ s in (0:ℝ)..r, I • h.edge (s • d) v) =
      K.act (Heat.tick t) (h.edge (r • d) u - u) := by
  have hc := (K.act (Heat.tick t)).continuous.comp (h.velocity d v)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    _ ((h.velocity d v).intervalIntegrable 0 r),map_sub,h.heated ht]
  have he : K.act (Heat.tick t) u = K.move t ((0:ℝ) • d) u := by simp
  rw [he]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (hint := hc.intervalIntegrable 0 r)
  intro s _
  change HasDerivAt _ (K.act (Heat.tick t) (I • h.edge (s • d) v)) _
  rw [map_smul,h.heated ht]
  exact h.step_deriv ht hD s

theorem boundary {u v : E}
    (hD : ∀ t, 0 < t → K.rate t d u = I • K.act (Heat.tick t) v) (r : ℝ) :
    (∫ s in (0:ℝ)..r, I • h.edge (s • d) v) = h.edge (r • d) u - u := by
  apply tendsto_nhds_unique_of_eventuallyEq (h.tick _) (h.tick _)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact h.integrated ht (hD t ht) r

theorem strong {u v : E}
    (hD : ∀ t, 0 < t → K.rate t d u = I • K.act (Heat.tick t) v) :
    HasDerivAt (fun r : ℝ => h.edge (r • d) u) (I • v) 0 := by
  have hc := h.velocity d v
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he := hd.add_const u
  simpa only [h.boundary hD,sub_add_cancel,zero_smul,h.zero] using he

end Nondegenerate
end ChargeLimit.Heat
