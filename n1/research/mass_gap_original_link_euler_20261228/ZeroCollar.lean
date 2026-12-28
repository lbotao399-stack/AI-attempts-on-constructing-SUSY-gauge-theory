import XuGap.MovingWilson
import XuGap.TupleLaw
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Undivided action on every link configuration

A zero collar has zero velocity by its minimum property. Away from
the open sign ball the product is locally zero, regardless of how
the bare series is defined there.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X : Type*} [TopologicalSpace X] {p : ℝ × X}
variable {n : ℕ} [NeZero n] {U : ℝ × X → Config n}

def pathWeight (β : ℝ) (U : ℝ × X → Config n) (p : ℝ × X) : ℂ :=
  (ActualFiniteSU2OverlapU01.gaugeDensity β (U p) : ℂ)

omit [TopologicalSpace X] in
theorem pathWeight_zero_iff (β : ℝ) :
    pathWeight β U p = 0 ↔ ActualFiniteSU2OverlapU01.gaugeDensity β (U p) = 0 :=
  Complex.ofReal_eq_zero

omit [TopologicalSpace X] in
theorem pathWeight_stationary (β : ℝ) (hz : pathWeight β U p = 0) :
    pathSpeed (pathWeight β U) p = 0 := by
  let w (t : ℝ) := ActualFiniteSU2OverlapU01.gaugeDensity β (U (t,p.2))
  have h0 : w p.1 = 0 := (pathWeight_zero_iff _).mp hz
  have hm : IsLocalMin w p.1 := by
    refine Eventually.of_forall fun t => ?_
    rw [h0]
    unfold w
    obtain ⟨V,hV⟩ := (tupleConfig_bijective n).2 (U (t,p.2))
    rw [← hV,tupleConfig_density]
    exact gaugeDensity_nonneg β V
  change deriv (fun t => (w t : ℂ)) p.1 = 0
  by_cases hd : DifferentiableAt ℝ w p.1
  · have hr := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 hd.hasDerivAt).deriv
    rw [hm.deriv_eq_zero,map_zero] at hr
    exact hr
  · apply deriv_zero_of_not_differentiableAt
    intro h
    exact hd (Complex.reCLM.differentiableAt.comp p.1 h)

variable [CompactSpace X] [FirstCountableTopology X]

theorem LinkRegular.weight (hu : LinkRegular U) (β : ℝ) : PathC1 (pathWeight β U) p :=
  (hu.density β).complex

theorem LinkRegular.weighted (hu : LinkRegular U) (β : ℝ)
    {F : ℝ × X → ℂ} (h : signBall (U p) → PathC1 F p) :
    PathC1 (fun z => pathWeight β U z * F z) p := by
  by_cases hw : signBall (U p)
  · exact (hu.weight β).mul (h hw)
  apply (pathC1_const (0 : ℂ)).congr
  filter_upwards [hu.vanish_off β hw] with q hq
  rw [(pathWeight_zero_iff β).mpr hq,zero_mul]

theorem LinkRegular.weighted_speed (hu : LinkRegular U) (β : ℝ)
    {F : ℝ × X → ℂ} (h : signBall (U p) → PathC1 F p) :
    pathSpeed (fun z => pathWeight β U z * F z) p =
      pathSpeed (pathWeight β U) p * F p + pathWeight β U p * pathSpeed F p := by
  by_cases hw : signBall (U p)
  · exact pathSpeed_mul (hu.weight β) (h hw)
  have he := hu.vanish_off β hw
  have hz := (pathWeight_zero_iff β).mpr he.self_of_nhds
  rw [pathWeight_stationary β hz,hz,zero_mul,zero_mul,zero_add]
  apply HasDerivAt.deriv
  apply (hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq
  have hc : ContinuousAt (fun t : ℝ => (t,p.2)) p.1 :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [hc.eventually he] with t ht
  rw [(pathWeight_zero_iff β).mpr ht,zero_mul]

theorem LinkRegular.zero_speed (hu : LinkRegular U) (β : ℝ)
    {F : ℝ × X → ℂ} (h : signBall (U p) → PathC1 F p) (hz : pathWeight β U p = 0) :
    pathSpeed (fun z => pathWeight β U z * F z) p = 0 := by
  rw [hu.weighted_speed β h,pathWeight_stationary β hz,hz,zero_mul,zero_mul,zero_add]

end XuGap

#print axioms XuGap.pathWeight_zero_iff
#print axioms XuGap.pathWeight_stationary
#print axioms XuGap.LinkRegular.weight
#print axioms XuGap.LinkRegular.weighted
#print axioms XuGap.LinkRegular.weighted_speed
#print axioms XuGap.LinkRegular.zero_speed
