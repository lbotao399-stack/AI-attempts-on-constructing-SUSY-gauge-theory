import XuGap.ActualSpectralEnergyGenerator
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
open MeasureTheory in
theorem actualEnergy_band_weighted_norm (x : T.resolution.smooth) (k : ℕ) :
    (1+(k:ℝ))^2 * ‖T.resolution.band k x‖^2 ≤
      ‖T.resolution.band k ((x + actualEnergyGenerator T x : T.resolution.smooth):H)‖^2 := by
  have hband : T.resolution.band k * T.cut ((k:ℝ)+1) = T.resolution.band k := by
    change T.read (sliceSymbol k)*T.read (energySymbol ((k:ℝ)+1)) = T.read (sliceSymbol k)
    rw [← T.mul (slice_bounded k) (energySymbol_bounded _)]
    congr 1
    funext p
    by_cases h : p.1 ≤ (k:ℝ)+1 <;> simp [sliceSymbol,energySymbol,h]
  have hbH : T.resolution.band k (actualEnergyGenerator T x) =
      T.read (fun p => sliceSymbol k p*(firstMoment ((k:ℝ)+1) p:ℂ)) x := by
    calc
      _ = T.resolution.band k (T.cut ((k:ℝ)+1) (actualEnergyGenerator T x)) := by
        rw [← ContinuousLinearMap.mul_apply,hband]
      _ = _ := by
        rw [actualEnergyGenerator_cut T ((k:ℝ)+1) x,← ContinuousLinearMap.mul_apply]
        change (T.read (sliceSymbol k)*T.read (fun p => (firstMoment ((k:ℝ)+1) p:ℂ))) x = _
        rw [← T.mul (slice_bounded k) (firstMoment_bounded _)]
  have hsym : BoundedSymbol (fun p => sliceSymbol k p + sliceSymbol k p*(firstMoment ((k:ℝ)+1) p:ℂ)) := by
    obtain ⟨C,hC⟩ := (slice_bounded k).2
    obtain ⟨D,hD⟩ := (firstMoment_bounded ((k:ℝ)+1)).2
    refine ⟨(slice_bounded k).1.add ((slice_bounded k).1.mul (firstMoment_bounded _).1),
      C+C*D,fun p => ?_⟩
    exact (norm_add_le _ _).trans (add_le_add (hC p) (by
      rw [norm_mul]
      exact mul_le_mul (hC p) (hD p) (norm_nonneg _) ((norm_nonneg _).trans (hC p))))
  have hprod := (slice_bounded k).product (firstMoment_bounded ((k:ℝ)+1))
  have hsum : T.read (fun p => sliceSymbol k p + sliceSymbol k p*(firstMoment ((k:ℝ)+1) p:ℂ)) =
      T.read (sliceSymbol k) + T.read (fun p => sliceSymbol k p*(firstMoment ((k:ℝ)+1) p:ℂ)) := by
    let f := sliceSymbol k
    let g := fun p => sliceSymbol k p*(firstMoment ((k:ℝ)+1) p:ℂ)
    have h := T.sub hsym hprod
    have he : (fun p => f p+g p-g p) = f := funext fun _ => add_sub_cancel_right _ _
    change T.read (fun p => f p+g p-g p) = _ at h
    rw [he] at h
    exact (sub_eq_iff_eq_add.mp h.symm)
  have hEq : T.resolution.band k ((x+actualEnergyGenerator T x:T.resolution.smooth):H) =
      T.read (fun p => sliceSymbol k p+sliceSymbol k p*(firstMoment ((k:ℝ)+1) p:ℂ)) x := by
    rw [Submodule.coe_add,map_add,hbH,hsum,ContinuousLinearMap.add_apply]
    rfl
  rw [hEq,T.square hsym]
  change (1+(k:ℝ))^2*‖T.read (sliceSymbol k) x‖^2 ≤ _
  rw [T.square (slice_bounded k),← MeasureTheory.integral_const_mul]
  letI := T.finite (x:H)
  have hI (f : FourMomentum → ℂ) (hf : BoundedSymbol f) : Integrable (fun p => ‖f p‖^2) (T.μ x) := by
    obtain ⟨C,hC⟩ := hf.2
    exact (integrable_const (C^2)).mono' (hf.1.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hC p) _)
  apply MeasureTheory.integral_mono ((hI _ (slice_bounded k)).const_mul _) (hI _ hsym)
  intro p
  change (1+(k:ℝ))^2*‖sliceSymbol k p‖^2 ≤
    ‖sliceSymbol k p+sliceSymbol k p*(firstMoment ((k:ℝ)+1) p:ℂ)‖^2
  unfold sliceSymbol
  split
  next h =>
    have hfirst : 1+(k:ℝ) ≤ 1+firstMoment ((k:ℝ)+1) p := by
      rw [firstMoment,if_pos h.2]
      rcases h.1 with rfl | hlt
      · simp
      · linarith [le_max_left p.1 0]
    have hp0 : 0 ≤ 1+firstMoment ((k:ℝ)+1) p :=
      (by positivity : 0 ≤ 1+(k:ℝ)).trans hfirst
    change (1+(k:ℝ))^2*‖(1:ℂ)‖^2 ≤ ‖(1:ℂ)+(1:ℂ)*(firstMoment ((k:ℝ)+1) p:ℂ)‖^2
    rw [norm_one,one_pow,mul_one,one_mul,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg hp0]
    exact pow_le_pow_left₀ (by positivity : 0 ≤ 1+(k:ℝ)) hfirst 2
  next h => simp

#print axioms XuGap.actualEnergy_band_weighted_norm
end XuGap
