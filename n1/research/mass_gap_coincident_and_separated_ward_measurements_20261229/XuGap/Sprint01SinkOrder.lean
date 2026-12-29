import XuGap.Sprint01CommonNormalizer

/-!
# From the W-first active mark to the sink-first measured pair

The selected pair has two letters of the same chirality. Its unmarked
read is zero, so the derivative of its factor 1-m drops out. Both
changes of order below are on the pinned source functional.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable (r : XuGap.ActualU1FiniteRegulator)
    (hν : ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 → (4:ℤ) ∣ indexValue r U)
    (w i : r.slots) (sep : w.1 ≠ i.1) (same : signAt w = signAt i)
include hν sep same

theorem selectedPair (U : r.gaugeConfig) (hu : gaugeDensity r.beta U ≠ 0) :
    fieldWord U 0 2 ![unitRow w, unitRow i] = 0 ∧
    HasDerivAt (fun m => fieldWord U m 2 ![unitRow w,unitRow i])
      (-slotRead r U true [w,i]) 0 := by
  have hs : (measured r.geometry.even).N w i = 0 := by
    change -charge w i = 0
    rw [siteSeparation w i sep, neg_zero]
  have h : (measured r.geometry.even).pair (original U) w i = 0 := by
    apply unmarkedVanish r U hu (hν U hu) [w,i]
    have hpm : signAt i = 1 ∨ signAt i = -1 := by unfold signAt; split <;> simp
    simp only [degree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, same]
    omega
  have hd := ketDerivative U (twoBlade w i)
  rw [ketIdentification r.geometry.even hu, pairRead r.geometry.even _ w i hs,
    pairCount, h, sub_zero] at hd
  simp_rw [twoBlade, field_read] at hd
  have h₀ := pairRead r.geometry.even (original U) w i hs
  rw [h, neg_zero, twoBlade, original, field_read] at h₀
  exact ⟨h₀, hd⟩

theorem sinkPair (U : r.gaugeConfig) (hu : gaugeDensity r.beta U ≠ 0) :
    fieldWord U 0 2 ![unitRow i, unitRow w] = 0 ∧
    HasDerivAt (fun m => fieldWord U m 2 ![unitRow i,unitRow w])
      (slotRead r U true [w,i]) 0 ∧
    HasDerivAt (fun m => leftSourceCoefficient U m 2 ![unitRow w,unitRow i])
      (slotRead r U true [w,i]) 0 := by
  obtain ⟨h, d⟩ := selectedPair r hν w i sep same U hu
  have t := d.neg
  rw [neg_neg] at t
  refine ⟨?_, ?_, ?_⟩
  · rw [pairOrder r.geometry.even, h, neg_zero]
  · simp_rw [pairOrder r.geometry.even U _ (unitRow i) (unitRow w)]
    exact t
  · norm_num [leftSourceCoefficient]
    exact t

theorem normalizedSink :
    HasDerivAt (fun m => expectation r.beta m 2
      (fun _ : r.gaugeConfig => ![unitRow i,unitRow w]))
      ((∫ U, (gaugeDensity r.beta U:ℂ) * slotRead r U true [w,i] ∂linkMeasure r.geometry.n) /
        denominator (n := r.geometry.n) r.beta 0) 0 := by
  let f := fun _ : r.gaugeConfig => ![unitRow i,unitRow w]
  have h := physicalResponse r hν f continuous_const
  have eq (U : r.gaugeConfig) :
      weightedMark r f U = (gaugeDensity r.beta U:ℂ) * slotRead r U true [w,i] := by
    by_cases hu : gaugeDensity r.beta U = 0
    · simp [weightedMark, hu]
    have d := ketDerivative U (blade (f U))
    rw [ketIdentification r.geometry.even hu] at d
    simp_rw [field_read] at d
    exact congrArg ((gaugeDensity r.beta U:ℂ) * ·)
      (d.unique (sinkPair r hν w i sep same U hu).2.1)
  simp_rw [eq] at h
  exact h

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.selectedPair
#print axioms XuGap.Sprint01.sinkPair
#print axioms XuGap.Sprint01.normalizedSink
