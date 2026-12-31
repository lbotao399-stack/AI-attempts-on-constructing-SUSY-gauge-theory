import ChargeLimit.BoostAmplitudes
import ChargeLimit.GaussianBridge

/-! Analytic vectors for boosts in the entire translation-fixed
subspace. No field operator is applied to such a vector. -/
noncomputable section
open Paper Filter MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace Topology
namespace ChargeLimit.Wedge
open Physical
variable {T : QuantumTheory} (W : SectorBase T)

lemma travel_continuous (x : Vacua.Fixed W) :
    Continuous (fun t => (travel W t x:T.H)) :=
  (W.poincare_continuous (x:T.H)).comp
    (continuous_const.prodMk (boost_continuous.comp continuous_neg))

def source (a : ℝ) (x : Vacua.Fixed W) (u : ℂ) (t : ℝ) : T.H :=
  conj (heat a u t) • (travel W (t/a) x:T.H)

lemma source_norm (a : ℝ) (x : Vacua.Fixed W) (u : ℂ) (t : ℝ) :
    ‖source W a x u t‖ = ‖heat a u t‖ * ‖(x:T.H)‖ := by
  rw [source,norm_smul,norm_conj,travel_norm]

lemma source_integrable (a : ℝ) (x : Vacua.Fixed W) (u : ℂ) :
    Integrable (source W a x u) := by
  have hc : Continuous (source W a x u) :=
    (show Continuous (fun t => conj (heat a u t)) by unfold heat; fun_prop).smul
      ((travel_continuous W x).comp (continuous_id.div_const a))
  apply ((bound_integrable ‖(a:ℂ)*u‖).mul_const ‖(x:T.H)‖).mono' hc.aestronglyMeasurable
  filter_upwards with t
  rw [source_norm]
  exact mul_le_mul_of_nonneg_right (heat_norm _ _ _ le_rfl) (norm_nonneg _)

lemma source_fixed (a : ℝ) (x : Vacua.Fixed W) (u : ℂ) :
    (∫ t, source W a x u t) ∈ Vacua.Fixed W := by
  intro y
  let L := (translations W).op y
  change L (∫ t, source W a x u t) = _
  rw [← L.integral_comp_comm (source_integrable W a x u)]
  apply integral_congr_ae
  filter_upwards with t
  exact (show source W a x u t ∈ Vacua.Fixed W from
    (Vacua.Fixed W).smul_mem _ (travel W (t/a) x).property) y

def gamma (a : ℝ) (x : Vacua.Fixed W) (u : ℂ) : Vacua.Fixed W :=
  ⟨_,source_fixed W a x u⟩

lemma gamma_apply (a : ℝ) (x : Vacua.Fixed W) (u : ℂ) :
    (gamma W a x u:T.H) = ∫ t, source W a x u t := rfl

lemma gamma_shift {a : ℝ} (ha : a ≠ 0) (x : Vacua.Fixed W) (u : ℂ) (r : ℝ) :
    gamma W a x (u+r) = travel W r (gamma W a x u) := by
  apply Subtype.ext
  let L := (T.poincare 0 (boost (-r))).toContinuousLinearEquiv.toContinuousLinearMap
  change (∫ t, source W a x (u+r) t) = L (∫ t, source W a x u t)
  rw [← L.integral_comp_comm (source_integrable W a x u),
    ← integral_add_right_eq_self (source W a x (u+r)) (a*r)]
  apply integral_congr_ae
  filter_upwards with t
  rw [source,heat_shift,show (t + a*r)/a = r + t/a by field_simp; ring,travel_add,
    source,map_smul]
  rfl

lemma gamma_read (a : ℝ) (x : Vacua.Fixed W) (u : ℂ) (v : T.H) :
    ⟪(gamma W a x u:T.H),v⟫_ℂ =
      ∫ t : ℝ, heat a u t * ⟪(travel W (t/a) x:T.H),v⟫_ℂ := by
  rw [gamma_apply,← inner_conj_symm,← integral_inner (source_integrable W a x u),
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  rw [inner_conj_symm,source,inner_smul_left,starRingEnd_apply,Complex.star_def,starRingEnd_apply]
  simp

lemma gamma_entire (a : ℝ) (x : Vacua.Fixed W) (v : T.H) :
    Differentiable ℂ fun u => ⟪(gamma W a x u:T.H),v⟫_ℂ := by
  simp_rw [gamma_read]
  apply heat_dominated a _ (C:=‖(x:T.H)‖ * ‖v‖)
  · intro t
    exact (norm_inner_le_norm _ _).trans (by rw [travel_norm])
  exact ((travel_continuous W x).comp (continuous_id.div_const a)).inner continuous_const

end ChargeLimit.Wedge
