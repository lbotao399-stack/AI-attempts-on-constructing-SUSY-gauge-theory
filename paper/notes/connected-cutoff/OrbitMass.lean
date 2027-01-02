import OrbitEnvelope
import MinorLaw

/-! # Absolute moments of the initial contracted mark

The comparison mass changes the gluino factor alone. The discontinuous
face condition and the action on the doubled gauge lattice are kept
exactly, and no configuration is divided by its massless amplitude.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
section Sharp
variable (N : Side) (clip : RG.Clip) (β t : ℝ)

/-- Unnormalized positive gauge measure of the actual sharp endpoint. -/
def sharpLaw : Measure (GaugeField (N*2)) :=
  (gaugeMeasure (N*2)).withDensity fun U =>
    ENNReal.ofReal (wilsonWeight 0 (actionCutoff t β (flowAction clip)) U)

theorem sharp_weight_nonneg (U : GaugeField (N*2)) :
    0 ≤ wilsonWeight 0 (actionCutoff t β (flowAction clip)) U := by
  rw [bare_weight]
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem sharp_weight_integrable :
    Integrable (fun U => wilsonWeight 0 (actionCutoff t β (flowAction clip)) U)
      (gaugeMeasure (N*2)) := by
  have hc : Continuous (fun U : GaugeField (N*2) => Real.exp (-(β * bareGauge clip (portLinks U)))) :=
    (continuous_const.mul (bareGauge_continuous clip)).neg.rexp
  have e : (fun U : GaugeField (N*2) => wilsonWeight 0 (actionCutoff t β (flowAction clip)) U) =
      (collar N t).indicator (fun U => Real.exp (-(β * bareGauge clip (portLinks U)))) := by
    funext U
    rw [bare_weight]
    by_cases h : U ∈ collar N t
    · rw [if_pos ((faceMask_iff U t).mpr h),Set.indicator_of_mem h]
    · rw [if_neg (mt (faceMask_iff U t).mp h),Set.indicator_of_notMem h]
  rw [e]
  exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    (collar_closed N t).measurableSet

instance sharpLaw_finite : IsFiniteMeasure (sharpLaw N clip β t) :=
  isFiniteMeasure_withDensity_ofReal (sharp_weight_integrable N clip β t).hasFiniteIntegral

theorem sharpLaw_regular (hs : t ≤ 1/2000) :
    ∀ᵐ U ∂sharpLaw N clip β t, Regular (fermionLinks U) := by
  rw [sharpLaw,ae_withDensity_iff' (sharp_weight_integrable N clip β t).aemeasurable.ennreal_ofReal]
  refine ae_of_all _ fun U hu => collar_regular hs ?_
  by_contra h
  apply hu
  rw [bare_weight,if_neg (mt (faceMask_iff U t).mp h),ENNReal.ofReal_zero]

theorem sharpLaw_integral (f : GaugeField (N*2) → ℂ) :
    (∫ U, f U ∂sharpLaw N clip β t) =
      ∫ U, (wilsonWeight 0 (actionCutoff t β (flowAction clip)) U : ℂ) * f U
        ∂gaugeMeasure (N*2) := by
  rw [sharpLaw,integral_withDensity_eq_integral_toReal_smul₀
    (sharp_weight_integrable N clip β t).aemeasurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sharp_weight_nonneg N clip β t U),Complex.real_smul]

theorem sharpLaw_norm_integral (f : GaugeField (N*2) → ℂ) :
    (∫ U, ‖f U‖ ∂sharpLaw N clip β t) =
      ∫ U, ‖(wilsonWeight 0 (actionCutoff t β (flowAction clip)) U : ℂ) * f U‖
        ∂gaugeMeasure (N*2) := by
  rw [sharpLaw,integral_withDensity_eq_integral_toReal_smul₀
    (sharp_weight_integrable N clip β t).aemeasurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (fun U => ‖f U‖)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  have hn := sharp_weight_nonneg N clip β t U
  rw [ENNReal.toReal_ofReal hn,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]

theorem sharpLaw_vacuum_eq (hs : t ≤ 1/2000) :
    (massPartition (opposite N) (sharpLaw N clip β t) 0 : ℂ) =
      ∫ U, seaDensity 0 (actionCutoff t β (flowAction clip)) (fun _ => (1 : Grassmann N)) U
        ∂gaugeMeasure (N*2) := by
    have h := sharpLaw_regular N clip β t hs
    rw [mass_partition_value (opposite N) h le_rfl zero_le_one]
    refine Eq.trans ?_ (sharpLaw_integral N clip β t
      (fun U => amplitude (opposite N) (fermionLinks U) 1))
    apply integral_congr_ae
    filter_upwards [h] with U hu
    rw [amplitude,map_one,YM.CF.act_one]
    exact (physical_vacuum _ _ hu).symm

theorem sharpLaw_vacuum (ht : 0 < t) (hs : t ≤ 1/2000) :
    0 < massPartition (opposite N) (sharpLaw N clip β t) 0 := by
  have he := sharpLaw_vacuum_eq N clip β t hs
  have hn := (sea_sharp (N:=N) clip β ht hs (tame_const 1)).2
  rw [← he] at hn
  exact lt_of_le_of_ne (integral_nonneg fun _ => norm_nonneg _)
    (Ne.symm (Complex.ofReal_ne_zero.mp hn))

end Sharp

variable {b B L : Side} {j r : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ d e : ℝ}
variable {q : RG.BudgetPoint}
variable (P : Grasp Y B δ) (clip : RG.Clip) (β : ℝ)
variable {A : Orbit (CSide b B) → Pane (CSide b B)}
variable (hr : Roof (CSide b B) d e r A) (ht : q.threshold ≤ d) (hu : d ≤ e) (he : e ≤ δ)
variable (k : P.roundZ ≤ (CSide b B).val)
include k hr ht hu he

theorem orbitMark_norm_integral {O : GaugeField (Domain b B) → Grassmann (CSide b B)}
    (hO : Tame O) :
    (∫ u, ‖beamZ _ (orbitMark P clip β O q.threshold u)‖ ∂city (CSide b B)) =
      ∫ U, ‖amplitude (opposite (CSide b B)) (fermionLinks U) (O U)‖
        ∂sharpLaw (CSide b B) clip β q.threshold := by
  have hs : q.threshold ≤ 1/2000 :=
    ((ht.trans hu).trans he).trans (by linarith only [P.baseY.2.1])
  have hm := read_links_preserve (CSide b B)
  have hi := (sea_sharp clip β q.threshold_pos hs hO).1.norm
  change (∫ u, ‖contraction (CSide b B) (orbitMark P clip β O q.threshold u)‖
    ∂integrationLaw (CSide b B)) = _
  simp_rw [roof_reading P clip β hr ht he k O]
  rw [sharpLaw_norm_integral]
  change _ = ∫ U, ‖seaDensity 0 (actionCutoff q.threshold β (flowAction clip)) O U‖
    ∂gaugeMeasure (Domain b B)
  rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable
    (show AEStronglyMeasurable (fun U =>
      ‖seaDensity 0 (actionCutoff q.threshold β (flowAction clip)) O U‖) _ from
      by rw [hm.map_eq]; exact hi.aestronglyMeasurable)).symm

theorem orbitMark_mass_bound {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) {n : ℕ}
    (x : Fin n → Paper.Lattice (CSide b B)) (l : Fin n → Paper.Field)
    (Z : Matrix Paper.Field Paper.Field ℂ) :
    (∫ u, ‖beamZ _ (orbitMark P clip β (ConnectedCutoff.column x l Z) q.threshold u)‖
      ∂city (CSide b B)) ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        massPartition (opposite (CSide b B)) (sharpLaw (CSide b B) clip β q.threshold) m := by
  have hs : q.threshold ≤ 1/2000 :=
    ((ht.trans hu).trans he).trans (by linarith only [P.baseY.2.1])
  rw [orbitMark_norm_integral P clip β hr ht hu he k (column_tame x l Z)]
  exact mass_moment (opposite (CSide b B)) (sharpLaw_regular _ clip β _ hs) hm hm1 x l Z

theorem orbitMark_vacuum_mass :
    (∫ u, beamZ _ (orbitMark P clip β (fun _ => (1 : Grassmann (CSide b B))) q.threshold u)
      ∂city (CSide b B)) =
    (massPartition (opposite (CSide b B)) (sharpLaw (CSide b B) clip β q.threshold) 0 : ℂ) := by
  have hs : q.threshold ≤ 1/2000 :=
    ((ht.trans hu).trans he).trans (by linarith only [P.baseY.2.1])
  rw [sharpLaw_vacuum_eq _ clip β _ hs]
  refine (roof_integral P clip β hr ht hu he k (tame_const 1)).2.trans ?_
  symm
  apply sea_integral
  intro U hU
  apply collar_regular hs
  apply (faceMask_iff U q.threshold).mp
  by_contra hn
  exact hU (by rw [bare_weight,if_neg hn])

theorem orbitMark_mass_ratio {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) {n : ℕ}
    (x : Fin n → Paper.Lattice (CSide b B)) (l : Fin n → Paper.Field)
    (Z : Matrix Paper.Field Paper.Field ℂ) :
    (∫ u, ‖beamZ _ (orbitMark P clip β (ConnectedCutoff.column x l Z) q.threshold u)‖
      ∂city (CSide b B)) /
    ‖∫ u, beamZ _ (orbitMark P clip β (fun _ => (1 : Grassmann (CSide b B))) q.threshold u)
      ∂city (CSide b B)‖ ≤
      (∏ i, ∑ a, ‖Z (l i) a‖ * minorFieldFactor (Real.sqrt m)⁻¹ a) *
        (massPartition (opposite (CSide b B)) (sharpLaw (CSide b B) clip β q.threshold) m /
         massPartition (opposite (CSide b B)) (sharpLaw (CSide b B) clip β q.threshold) 0) := by
  have hs : q.threshold ≤ 1/2000 :=
    ((ht.trans hu).trans he).trans (by linarith only [P.baseY.2.1])
  have h0 := sharpLaw_vacuum (CSide b B) clip β _ q.threshold_pos hs
  rw [orbitMark_vacuum_mass P clip β hr ht hu he k,Complex.norm_real,Real.norm_of_nonneg h0.le,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (orbitMark_mass_bound P clip β hr ht hu he k hm hm1 x l Z) h0.le

end
end Paper.Occupied
