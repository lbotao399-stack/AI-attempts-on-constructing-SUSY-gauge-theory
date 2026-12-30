import SeaFrames.Difference

/-! A record unchanged outside a marked event reads at most the original variation on that event. The event need not itself be recorded. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {i j t : Label s.reference.geometry.n}
variable {Y : Type*} [mY : MeasurableSpace Y] {R : Field s × ℝ → Y}

include hs in
theorem outside_record (hf : Controlled s f A) (hw : Controlled s w B)
    (fi : Rooted i f) (wj : Rooted j w)
    (hi : tone t i = -1) (hj : tone t j = 1) (hr : Measurable R)
    {E : Set (Field s × ℝ)} (he : MeasurableSet E)
    (ho : ∀ p, p ∉ E → R (shiftPoint (twist t) p) = R p) :
    best s f (pairedFamily s w) (MeasurableSpace.comap R mY) ≤
      (SeaRecords.variation s f (pairedFamily s w)).real E := by
  haveI := finite hs hf (paired_control hw)
  obtain ⟨q,hq,hb,e⟩ := (restricted_optimum hs hf (paired_control hw) hr.comap_le).1
  have hm : Measurable q := hq.mono hr.comap_le le_rfl
  have h := twist_cost hs hf hw fi wj hi hj hm hb
  let μ := SeaRecords.variation s f (pairedFamily s w)
  let D := fun p => q p - q (shiftPoint (twist t) p)
  have bound (p) : ‖D p‖ ≤ 2 := by
    exact (norm_sub_le ..).trans (by linarith [hb p, hb (shiftPoint (twist t) p)])
  have hiD : Integrable D μ :=
    (integrable_const (2:ℝ)).mono'
      (hm.sub (hm.comp (shift_measurable (twist t)))).aestronglyMeasurable
      (Filter.Eventually.of_forall bound)
  have k : (∫ p, ‖D p‖ ∂μ) ≤ ∫ p, E.indicator (fun _ => (2:ℝ)) p ∂μ := by
    refine integral_mono hiD.norm ((integrable_const _).indicator he) (fun p => ?_)
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp]
      exact bound p
    · rw [Set.indicator_of_not_mem hp]
      simp [D, constant_on_fibers hq (ho p hp)]
  rw [integral_indicator he, setIntegral_const, smul_eq_mul, mul_comm] at k
  rw [← e]
  exact le_of_mul_le_mul_left (h.trans k) (by norm_num : (0:ℝ) < 2)

#print axioms XuGap.SeaFrames.outside_record

end XuGap.SeaFrames
