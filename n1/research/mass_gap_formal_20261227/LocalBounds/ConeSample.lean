import LocalBounds.ConeWeight

/-!
# Exact compression to a finite joint distribution on Light × ℂ⁴

Only the four columns at the selected energy are sampled, not points in
the original spectral space. Their common scale is put in the measure.
Every measurable complex linear combination has the same squared integral
after restoring the known energy weight. This includes interference terms.
-/
noncomputable section
open MeasureTheory Filter Set Topology Classical
open scoped InnerProductSpace ENNReal
namespace XuGap
open Compose Spectral
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5400

def Compose.toLight (p : Four) : Light := if h : p ∈ nullPart then ⟨p,h⟩ else pole

theorem Compose.to_light_val {p : Four} (h : p ∈ nullPart) : (toLight p).val = p := by
  rw [toLight,dif_pos h]

theorem Compose.to_light_measurable : Measurable toLight := by
  apply light_embedding.measurable_comp_iff.mp
  have e : ((fun p : Light => p.val) ∘ toLight) = fun p => if p ∈ nullPart then p else pole.val := by
    funext p
    by_cases h : p ∈ nullPart <;> simp [toLight,h]
  rw [e]
  exact Measurable.ite meas_null measurable_id measurable_const

def Compose.unitColumn (x : Column4) := ‖x‖⁻¹ • x
def Compose.clipColumn (x : Column4) := if ‖x‖ ≤ 1 then x else 0

theorem Compose.unit_column_measurable : Measurable unitColumn :=
  measurable_id.norm.inv.smul measurable_id

theorem Compose.clip_column_measurable : Measurable clipColumn :=
  Measurable.ite (measurableSet_le measurable_id.norm measurable_const)
    measurable_id measurable_const

theorem Compose.clip_column_bound (x : Column4) : ‖clipColumn x‖ ≤ 1 := by
  unfold clipColumn
  split
  · assumption
  · rw [norm_zero]; exact zero_le_one

theorem Compose.clip_unit (x : Column4) : clipColumn (unitColumn x) = unitColumn x := by
  have h : ‖unitColumn x‖ ≤ 1 := by
    rw [unitColumn,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    by_cases hz : x = 0
    · simp [hz]
    rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  exact if_pos h

def Compose.restore (d : ℕ → ℝ) (p : Light) (x : Column4) : Column4 :=
  (d (bandLabel p.val))⁻¹ • clipColumn x

theorem Compose.restore_measurable (d : ℕ → ℝ) :
    Measurable (Function.uncurry (restore d)) :=
  ((measurable_of_countable d).comp
    ((light_embedding.measurable.comp measurable_fst).fst.nat_ceil)).inv.smul
    (clip_column_measurable.comp measurable_snd)

theorem Compose.restore_inverse {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (p : Light) (x : Column4) :
    (d (bandLabel p.val) * ‖x‖) • restore d p (unitColumn x) = x := by
  rw [restore,clip_unit,smul_smul,mul_right_comm,mul_inv_cancel₀ (hd _).ne',one_mul,unitColumn]
  by_cases h : x = 0
  · simp [h]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

variable {X : Type*} [MeasurableSpace X] {η : Measure X}
    {k : X → Four} {F : ℕ → X → Column4}

def Compose.sample (k : X → Four) (F : ℕ → X → Column4) (a : X) : Light × Column4 :=
  (toLight (k a),unitColumn (chosenVector k F a))

theorem Compose.sample_measurable (hk : Measurable k) (hf : ∀ n, Measurable (F n)) :
    Measurable (sample k F) :=
  (to_light_measurable.comp hk).prodMk (unit_column_measurable.comp (chosen_measurable hk hf))

def Compose.sampleMeasure (η : Measure X) (k : X → Four) (F : ℕ → X → Column4)
    (d : ℕ → ℝ) : Measure (Light × Column4) :=
  ((η.restrict (k ⁻¹' nullPart)).withDensity
    (fun a => ENNReal.ofReal (gain k F d a ^ 2))).map (sample k F)

theorem Compose.sample_finite (k : X → Four) (hf : ∀ n, Measurable (F n))
    (h : ∀ n, costMass η F n < ∞) :
    IsFiniteMeasure (sampleMeasure η k F (coneScale (costMass η F))) := by
  let g := fun a => ENNReal.ofReal (gain k F (coneScale (costMass η F)) a ^ 2)
  letI : IsFiniteMeasure ((η.restrict (k ⁻¹' nullPart)).withDensity g) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) (gain_finite hf h k)
  unfold sampleMeasure
  infer_instance

def Compose.linearTest (w y : Column4) : ℂ := ∑ i, w i * y i

theorem Compose.linear_test_smul (w y : Column4) (t : ℝ) :
    linearTest w (t • y) = t • linearTest w y := by
  simp only [linearTest,Pi.smul_apply,Finset.smul_sum,mul_smul_comm]

theorem Compose.linear_test_measurable {A : Type*} [MeasurableSpace A] {w y : A → Column4}
    (hw : Measurable w) (hy : Measurable y) : Measurable (fun a => linearTest (w a) (y a)) :=
  Finset.measurable_sum _ (fun i _ =>
    ((measurable_pi_apply i).comp hw).mul ((measurable_pi_apply i).comp hy))

def Compose.sampleCost (d : ℕ → ℝ) (w : Light → Column4) (a : Light × Column4) :=
  ENNReal.ofReal (‖linearTest (w a.1) (restore d a.1 a.2)‖^2)

theorem Compose.sample_cost_measurable (d : ℕ → ℝ) {w : Light → Column4} (hw : Measurable w) :
    Measurable (sampleCost d w) :=
  ((linear_test_measurable (hw.comp measurable_fst) (restore_measurable d)).norm.pow_const
    2).ennreal_ofReal

theorem Compose.sample_identity (hk : Measurable k) (hf : ∀ n, Measurable (F n))
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) {w : Light → Column4} (hw : Measurable w) :
    (∫⁻ y, sampleCost d w y ∂sampleMeasure η k F d) =
      ∫⁻ a in k ⁻¹' nullPart, ENNReal.ofReal
        (‖linearTest (w (toLight (k a))) (chosenVector k F a)‖^2) ∂η := by
  have mg : Measurable (fun a => ENNReal.ofReal (gain k F d a ^ 2)) :=
    ((gain_measurable hk hf d).pow_const 2).ennreal_ofReal
  have mm := sample_measurable hk hf
  have mc := sample_cost_measurable d hw
  rw [sampleMeasure,lintegral_map mc mm,
    lintegral_withDensity_eq_lintegral_mul _ mg (show Measurable (fun a => sampleCost d w (sample k F a)) from mc.comp mm)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hk meas_null)] with a ha
  have ha' : k a ∈ nullPart := ha
  have gpos : 0 ≤ gain k F d a := mul_nonneg (hd _).le (norm_nonneg _)
  change ENNReal.ofReal (gain k F d a ^ 2) *
    ENNReal.ofReal (‖linearTest (w (toLight (k a))) (restore d (toLight (k a))
      (unitColumn (chosenVector k F a)))‖^2) = _
  have u : gain k F d a • restore d (toLight (k a)) (unitColumn (chosenVector k F a)) =
      chosenVector k F a := by
    have t := restore_inverse hd (toLight (k a)) (chosenVector k F a)
    rw [to_light_val ha'] at t
    exact t
  rw [← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,
    ← Real.norm_of_nonneg gpos,← norm_smul,← linear_test_smul,u]

#print axioms XuGap.Compose.to_light_val
#print axioms XuGap.Compose.to_light_measurable
#print axioms XuGap.Compose.unit_column_measurable
#print axioms XuGap.Compose.clip_column_measurable
#print axioms XuGap.Compose.clip_column_bound
#print axioms XuGap.Compose.clip_unit
#print axioms XuGap.Compose.restore_measurable
#print axioms XuGap.Compose.restore_inverse
#print axioms XuGap.Compose.sample_measurable
#print axioms XuGap.Compose.sample_finite
#print axioms XuGap.Compose.linear_test_smul
#print axioms XuGap.Compose.linear_test_measurable
#print axioms XuGap.Compose.sample_cost_measurable
#print axioms XuGap.Compose.sample_identity
end XuGap
