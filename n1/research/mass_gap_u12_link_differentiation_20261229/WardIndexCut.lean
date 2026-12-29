import XuGap.WardEquations
import XuGap.IndexSector

/-!
# Haar differentiation at a fixed signed index

On the nonzero gauge collar the continuous extended axial trace is
integer valued. At a point of zero weight near a chosen trace level,
the restricted integrand can still be identified on a full neighborhood.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1GaugeContinuityU01
namespace XuGap.Measured

theorem int_separated {i j : ℤ} (h : ‖(i:ℂ) - j‖ < 1) : i = j := by
  rw [← Int.cast_sub,Complex.norm_intCast,← Int.cast_abs] at h
  have h' : |i-j| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

variable (r : XuGap.ActualU1FiniteRegulator)

def traceClass (j : ℤ) : Set r.gaugeConfig :=
  {U | (axialExtension r U).trace = (j:ℂ)}

def liveClass (j : ℤ) : Set r.gaugeConfig :=
  {U | gaugeDensity r.beta U ≠ 0 ∧ indexValue r U = j}

theorem trace_cont : Continuous (fun U => (axialExtension r U).trace) := by
  unfold Matrix.trace
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp ((continuous_apply i).comp (axialExtension_continuous r))

theorem class_live (j : ℤ) :
    liveClass r j = {U | gaugeDensity r.beta U ≠ 0} ∩ traceClass r j := by
  ext U
  change (_ ∧ _) ↔ _ ∧ _
  apply and_congr_right
  intro h
  simp only [traceClass,Set.mem_setOf_eq,axialExtension_eq r U h,axial_index r U h,
    Int.cast_inj]

theorem trace_closed (j : ℤ) : IsClosed (traceClass r j) :=
  isClosed_eq (trace_cont r) continuous_const

theorem live_measurable (j : ℤ) : MeasurableSet (liveClass r j) := by
  rw [class_live]
  exact (isOpen_ne_fun (gaugeDensity_continuous r.beta) continuous_const).measurableSet.inter
    (trace_closed r j).measurableSet

variable {f : r.gaugeConfig → ℂ} (hz : ∀ U, gaugeDensity r.beta U = 0 → f U = 0)

include hz in
theorem class_near (j : ℤ) (U : r.gaugeConfig) (hu : U ∈ traceClass r j) :
    f =ᶠ[𝓝 U] (liveClass r j).indicator f := by
  have ht : ∀ᶠ V in 𝓝 U, ‖(axialExtension r V).trace - (j:ℂ)‖ < 1 :=
    ((trace_cont r).sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by
        change (axialExtension r U).trace = (j:ℂ) at hu
        simp [hu]))
  filter_upwards [ht] with V hv
  by_cases hl : gaugeDensity r.beta V = 0
  · rw [Set.indicator_of_not_mem (show V ∉ liveClass r j from fun h => h.1 hl),hz V hl]
  · rw [axialExtension_eq r V hl,axial_index r V hl] at hv
    exact (Set.indicator_of_mem (show V ∈ liveClass r j from ⟨hl,int_separated hv⟩) f).symm

theorem class_far (j : ℤ) (U : r.gaugeConfig) (hu : U ∉ traceClass r j) :
    (fun _ => (0:ℂ)) =ᶠ[𝓝 U] (liveClass r j).indicator f := by
  filter_upwards [(trace_closed r j).isOpen_compl.mem_nhds hu] with V hv
  rw [class_live,Set.indicator_of_not_mem (show V ∉ _ ∩ traceClass r j from fun h => hv h.2)]

#print axioms XuGap.Measured.int_separated
#print axioms XuGap.Measured.traceClass
#print axioms XuGap.Measured.liveClass
#print axioms XuGap.Measured.trace_cont
#print axioms XuGap.Measured.class_live
#print axioms XuGap.Measured.trace_closed
#print axioms XuGap.Measured.live_measurable
#print axioms XuGap.Measured.class_near
#print axioms XuGap.Measured.class_far

end XuGap.Measured
