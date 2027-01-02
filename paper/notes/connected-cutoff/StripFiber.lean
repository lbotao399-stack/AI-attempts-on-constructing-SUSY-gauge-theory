import CrossPhysical
import StripMassLaw

/-! # The heat numerator on a diagonal strip fiber

The half law can be singular. If the strip energy is constant on its
paired support then the heat numerator under the conditional Wilson
law is nonnegative. No normalization or vacuum assumption is needed.
-/
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock YM.CF.Reflect NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace BoundedContinuousFunction ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section

variable {N : ℕ+} (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (G : GaugeField (N*2)) (ν : Measure (GaugeField (N*2))) [IsFiniteMeasure ν]

def spliceMeasure : Measure (GaugeField (N*2)) :=
  (ν.prod ν).map fun z => splice G z.1 z.2

instance spliceMeasure_finite : IsFiniteMeasure (spliceMeasure G ν) := by
  unfold spliceMeasure
  infer_instance

def spliceLaw (w : SU2 → ℝ) : Measure (GaugeField (N*2)) :=
  (spliceMeasure G ν).withDensity fun U => ENNReal.ofReal (wilsonWeight β w U)

include hw in
theorem spliceLaw_finite : IsFiniteMeasure (spliceLaw β G ν w) :=
  isFiniteMeasure_withDensity_ofReal
    ((wilsonFamily N β hw).continuous.integrable_of_hasCompactSupport
      (μ:=spliceMeasure G ν) (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

omit [IsFiniteMeasure ν] in
include hw in
theorem spliceLaw_regular : ∀ᵐ U ∂spliceLaw β G ν w, Regular (fermionLinks U) := by
  let W := wilsonFamily N β hw
  have hW : Continuous (wilsonWeight (N:=N*2) β w) := W.continuous
  rw [spliceLaw,ae_withDensity_iff hW.measurable.ennreal_ofReal]
  exact ae_of_all _ fun U hu => W.regular U (fun h => hu (by change wilsonWeight β w U = 0 at h; simp [h]))

omit [IsFiniteMeasure ν] in
include hw in
theorem spliceLaw_integral (f : GaugeField (N*2) → ℂ) :
    (∫ U, f U ∂spliceLaw β G ν w) =
      ∫ U, (wilsonWeight β w U : ℂ) * f U ∂spliceMeasure G ν := by
  let W := wilsonFamily N β hw
  have hW : Continuous (wilsonWeight (N:=N*2) β w) := W.continuous
  rw [spliceLaw,integral_withDensity_eq_integral_toReal_smul
    hW.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ wilsonWeight β w U from W.nonneg U),Complex.real_smul]

variable (cut : Lattice N) (hN : Even N.val) {b : Bool}
    (O : GaugeField (N*2) → Grassmann N)
    (hO : Continuous fun U => rawSource (physicalJ N) (physicalJ_skew N) (O U))
    (F : CBox (GaugeField (N*2)) (Component N))
    (hF : Hut (timeSide N) b F)
    (hpair : ∀ X Y, rawSource (physicalJ N) (physicalJ_skew N) (O (splice G X Y)) =
      chord b • (theta (reflectionUnit cut) (F Y) * F X))

include hw hN hO hF hpair in
theorem splice_thermal_nonneg (t : ℝ) (ht : 0 ≤ t) (j : ℕ) :
    0 ≤ ∫ U, (reflectedWeight β w cut t j U : ℂ) * thermalReading cut U t (O U)
      ∂spliceMeasure G ν := by
  have hc : Continuous (fun U => (reflectedWeight β w cut t j U : ℂ) * thermalReading cut U t (O U)) := (Complex.continuous_ofReal.comp (reflectedWeight_continuous β hw cut t j)).mul
    (thermal_seat_continuous cut t O hO)
  rw [spliceMeasure,integral_map (splice_continuous G).measurable.aemeasurable
    hc.aestronglyMeasurable]
  obtain ⟨C,hC,he⟩ := physical_crossing_faced cut hN G
  let W := fun X => sideWeight β w G X * halfWeight cut t j X
  have hW : Continuous W := (sideWeight_continuous β hw G).mul (halfWeight_continuous cut t j)
  have hp := weighted_cloud_nonneg (reflectionUnit cut) (referenceSet N)
    (reflectionUnit_reference cut) (reflectionUnit_side cut hN) ν hF
    (halfLayer_sector cut t) seedLayer_sector
    (hC.raise (t/2) (div_nonneg ht (by norm_num))) W hW
  have h0 : 0 ≤ (planeWeight β w G : ℂ) := Complex.zero_le_real.mpr (planeWeight_nonneg β hw G)
  refine le_of_le_of_eq (mul_nonneg h0 hp) ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [cloud_seat cut t hN G z.1 z.2 F _ (hpair z.1 z.2) C (he _ _),
    reflectedWeight_splice β hw]
  unfold W
  push_cast
  ring

omit [IsFiniteMeasure ν] in
include hw hN in
theorem splice_thermal_identity :
    let t := 8 * Real.log (N.val:ℝ)^2
    let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    (2:ℂ)^(6*N.val^4) * heatMoment cut (stripLaw cut t j (spliceLaw β G ν w)) O =
      ∫ U, (reflectedWeight β w cut t j U : ℂ) * thermalReading cut U t (O U)
        ∂spliceMeasure G ν := by
  intro t j
  rw [heat_strip_formula cut _ hN,spliceLaw_integral β hw,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [reflectedWeight]
  by_cases h : wilsonWeight β w U = 0
  · simp only [h,Complex.ofReal_zero,zero_mul,mul_zero]
  rw [thermal_reading_eq cut U ((wilsonFamily N β hw).regular U h)]
  push_cast
  ring

include hw hN hO hF hpair in
theorem splice_heat_nonneg
    (hstrip : let t := 8 * Real.log (N.val:ℝ)^2
              let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
              ∃ r : ℝ, 0 < r ∧ ∀ᵐ U ∂spliceMeasure G ν, stripWeight cut t j U = r) :
    0 ≤ heatMoment cut (spliceLaw β G ν w) O := by
  let t := 8 * Real.log (N.val:ℝ)^2
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  let μ := spliceLaw β G ν w
  obtain ⟨r,hr,he⟩ := hstrip
  have he' : ∀ᵐ U ∂μ, stripWeight cut t j U = r :=
    he.filter_mono (Measure.AbsolutelyContinuous.ae_le (withDensity_absolutelyContinuous _ _))
  have eq : heatMoment cut (stripLaw cut t j μ) O = (r:ℂ) * heatMoment cut μ O := by
    rw [heatMoment,heatMoment,stripLaw_integral,← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [he'] with U hU
    rw [hU]
  have hi := splice_thermal_nonneg β hw G ν cut hN O hO F hF hpair t (by unfold t; positivity) j
  have hj : 0 ≤ (2:ℂ)^(6*N.val^4) * heatMoment cut (stripLaw cut t j μ) O :=
    hi.trans_eq (splice_thermal_identity β hw G ν cut hN O).symm
  rw [eq,← mul_assoc] at hj
  have ha : 0 < (2:ℂ)^(6*N.val^4) * (r:ℂ) :=
    mul_pos (pow_pos (by norm_num) _) (Complex.zero_lt_real.mpr hr)
  simpa only [mul_div_cancel_left₀ _ ha.ne'] using div_nonneg hj ha.le

end
end Paper.Reflection
