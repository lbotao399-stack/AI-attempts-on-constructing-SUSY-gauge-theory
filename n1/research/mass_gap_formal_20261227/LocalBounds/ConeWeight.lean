import LocalBounds.SpinGap

/-!
# Finite measure for the four vacuum columns

The original joint chart can have arbitrary multiplicity and need not
have a sigma-finite measure. At each momentum we choose one finite energy
level. A positive weight depending only on that label makes the sum over
labels finite. The reciprocal is put back in the fibre, pointwise.
-/
noncomputable section
open MeasureTheory Filter Set Topology Classical
open scoped InnerProductSpace ENNReal
namespace XuGap
open Compose Spectral
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5400

abbrev Compose.Column4 := Fin 4 → ℂ

def Compose.squareCost (x : Column4) := ENNReal.ofReal (‖x‖^2)

theorem Compose.square_cost_measurable : Measurable squareCost :=
  (measurable_id.norm.pow_const 2).ennreal_ofReal

theorem Compose.square_cost_bound (x : Column4) :
    squareCost x ≤ ∑ i, ENNReal.ofReal (‖x i‖^2) := by
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  have hmax : ‖x‖ ≤ ‖x i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => h j (Finset.mem_univ _))
  exact le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hmax 2))
    (Finset.single_le_sum (f := fun j => ENNReal.ofReal (‖x j‖^2)) (fun _ _ => bot_le) hi)

variable {X : Type*} [MeasurableSpace X] {η : Measure X}

theorem Compose.square_cost_finite (v : Fin 4 → Lp ℂ 2 η) :
    (∫⁻ a, squareCost (fun i => v i a) ∂η) < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono fun a => square_cost_bound (fun i => v i a)) ?_
  rw [lintegral_finset_sum _ (fun i _ =>
    (((Lp.stronglyMeasurable (v i)).norm.measurable.pow_const 2).ennreal_ofReal))]
  apply ENNReal.sum_lt_top.mpr
  intro i _
  rw [← fibre_norm]
  exact ENNReal.ofReal_lt_top

def Compose.coneScale (m : ℕ → ℝ≥0∞) (n : ℕ) : ℝ :=
  Real.sqrt (((1:ℝ)/2)^n / (1 + (m n).toReal))

theorem Compose.cone_scale_pos (m : ℕ → ℝ≥0∞) (n : ℕ) : 0 < coneScale m n := by
  unfold coneScale
  positivity

theorem Compose.cone_scale_estimate {m : ℕ → ℝ≥0∞} (n : ℕ) (h : m n < ∞) :
    ENNReal.ofReal (coneScale m n ^ 2) * m n ≤ (ENNReal.ofReal (1/2)) ^ n := by
  have t : coneScale m n ^ 2 = ((1:ℝ)/2)^n / (1+(m n).toReal) := Real.sq_sqrt (by positivity)
  rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
  calc
    _ = ENNReal.ofReal (coneScale m n ^ 2 * (m n).toReal) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_toReal h.ne]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [t,div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < 1+(m n).toReal)).mpr
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem Compose.select_measurable {Y : Type*} [MeasurableSpace Y]
    {l : X → ℕ} (hl : Measurable l) {f : ℕ → X → Y} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => f (l x) x) := by
  intro A hA
  have e : (fun x => f (l x) x) ⁻¹' A = ⋃ n : ℕ, l ⁻¹' {n} ∩ (f n) ⁻¹' A := by
    ext x
    simp
  rw [e]
  exact MeasurableSet.iUnion fun n => (hl (measurableSet_singleton n)).inter (hf n hA)

def Compose.costMass (η : Measure X) (F : ℕ → X → Column4) (n : ℕ) :=
  ∫⁻ a, squareCost (F n a) ∂η

def Compose.chosenVector (k : X → Four) (F : ℕ → X → Column4) (a : X) :=
  F (bandLabel (k a)) a

def Compose.gain (k : X → Four) (F : ℕ → X → Column4) (d : ℕ → ℝ) (a : X) :=
  d (bandLabel (k a)) * ‖chosenVector k F a‖

theorem Compose.chosen_measurable {k : X → Four} (hk : Measurable k)
    {F : ℕ → X → Column4} (hf : ∀ n, Measurable (F n)) : Measurable (chosenVector k F) :=
  select_measurable hk.fst.nat_ceil hf

theorem Compose.gain_measurable {k : X → Four} (hk : Measurable k)
    {F : ℕ → X → Column4} (hf : ∀ n, Measurable (F n)) (d : ℕ → ℝ) :
    Measurable (gain k F d) :=
  ((measurable_of_countable d).comp hk.fst.nat_ceil).mul (chosen_measurable hk hf).norm

theorem Compose.gain_finite {F : ℕ → X → Column4} (hf : ∀ n, Measurable (F n))
    (h : ∀ n, costMass η F n < ∞) (k : X → Four) :
    (∫⁻ a, ENNReal.ofReal (gain k F (coneScale (costMass η F)) a ^ 2) ∂η) < ∞ := by
  let d := coneScale (costMass η F)
  let f := fun n a => ENNReal.ofReal (d n ^ 2) * squareCost (F n a)
  have mf (n : ℕ) : Measurable (f n) :=
    measurable_const.mul (square_cost_measurable.comp (hf n))
  have bound (a : X) : ENNReal.ofReal (gain k F d a ^ 2) ≤ ∑' n, f n a := by
    refine le_trans ?_ (ENNReal.le_tsum (f := fun n => f n a) (bandLabel (k a)))
    rw [gain,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    exact le_rfl
  have c (n : ℕ) : (∫⁻ a, f n a ∂η) ≤ ENNReal.ofReal (1/2) ^ n := by
    unfold f
    rw [lintegral_const_mul _ (show Measurable (fun a => squareCost (F n a)) from
      square_cost_measurable.comp (hf n))]
    exact cone_scale_estimate n (h n)
  refine lt_of_le_of_lt (lintegral_mono bound) ?_
  rw [lintegral_tsum (fun n => (mf n).aemeasurable)]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum c) ?_
  rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by
    rw [ENNReal.ofReal_lt_one]
    norm_num))

#print axioms XuGap.Compose.square_cost_measurable
#print axioms XuGap.Compose.square_cost_bound
#print axioms XuGap.Compose.square_cost_finite
#print axioms XuGap.Compose.cone_scale_pos
#print axioms XuGap.Compose.cone_scale_estimate
#print axioms XuGap.Compose.select_measurable
#print axioms XuGap.Compose.chosen_measurable
#print axioms XuGap.Compose.gain_measurable
#print axioms XuGap.Compose.gain_finite
end XuGap
