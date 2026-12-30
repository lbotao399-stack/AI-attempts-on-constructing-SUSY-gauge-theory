import RegularTransport

/-!
# Locality of the differential on smooth compact tests
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}

theorem covariant_local (ε : ℝ) (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    {x : Vec} (h : f =ᶠ[𝓝 x] g) (i : Fin 4) :
    covariant ε f i x = covariant ε g i x := by
  have c : Tendsto (fun t : ℝ => x+t • e i) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t • e i) by fun_prop).tendsto 0
  apply (parallel_derivative ε (regular_two a) i x).unique
  apply (parallel_derivative ε (regular_two b) i x).congr_of_eventuallyEq
  filter_upwards [h.comp_tendsto c] with t q
  rw [parallel_actual,parallel_actual,show f (x+t • e i) = g (x+t • e i) from q]

theorem covariant_zero (ε : ℝ) (i : Fin 4) (x : Vec) : covariant ε 0 i x = 0 := by
  apply (parallel_derivative ε (v:=0) (by exact contDiff_const) i x).unique
  simp_rw [parallel_actual,Pi.zero_apply,map_zero]
  exact hasDerivAt_const _ _

theorem dirac_support (ε : ℝ) (a : ContDiff ℝ ∞ f) :
    Function.support (continuumDirac ε f) ⊆ tsupport f := by
  intro x
  contrapose!
  intro h
  simp only [Function.mem_support,ne_eq,not_not,dirac_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [covariant_local ε a (g:=0) contDiff_const
    (not_mem_tsupport_iff_eventuallyEq.mp h),covariant_zero,map_zero]

theorem dirac_compact (ε : ℝ) (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    HasCompactSupport (continuumDirac ε f) :=
  HasCompactSupport.of_support_subset_isCompact b (dirac_support ε a)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.covariant_local
#print axioms XuGap.MagneticGrid.covariant_zero
#print axioms XuGap.MagneticGrid.dirac_support
#print axioms XuGap.MagneticGrid.dirac_compact
