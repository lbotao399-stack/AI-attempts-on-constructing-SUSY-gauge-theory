import ChargeLimit.FreeCluster

/-! Homogeneity including the Lebesgue volume elements, with the
unnormalized profiles of Paper.Target. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Free
open Physical Tubes

variable {r : ℝ}

lemma line_dilate (hr : 0 < r) (a b : Color) (x : X) :
    line a b (r • x) = ((r:ℂ)^3)⁻¹ • line a b x := by
  apply (eq_inv_smul_iff₀ (by exact_mod_cast (pow_ne_zero 3 hr.ne'))).mpr
  exact line_scale _ _ hr _

lemma weight_dilate (hr : 0 < r) (g : Test) (p : Pair) :
    weight (dilate r g) (r • p) = weight g p := by
  simp only [weight,Prod.smul_fst,Prod.smul_snd,reflect_dilate hr,dilate_at hr]

lemma pair_dilate (hr : 0 < r) (p : Pair) :
    pair (r • p) = ((r:ℂ)^6)⁻¹ * pair p := by
  simp only [pair,Prod.smul_fst,Prod.smul_snd,← smul_sub,line_dilate hr,
    Matrix.det_smul,Fintype.card_fin,Finset.mul_sum,inv_pow,← pow_mul]

lemma tick_dilate (r t : ℝ) : tick (t*r) = r • tick t := by
  ext i
  by_cases hi : i = 3
  · subst i
    rw [PiLp.smul_apply,tick_time,tick_time,smul_eq_mul,mul_comm]
  · simp [tick,hi]

lemma doubled_dilate (hr : 0 < r) (t : ℝ) (p : Double) :
    doubled (t*r) (r • p) = ((r:ℂ)^12)⁻¹ * doubled t p := by
  simp only [doubled,four,tick_dilate r,Prod.smul_fst,Prod.smul_snd,← smul_sub,← smul_add,
    line_dilate hr,← Matrix.fromBlocks_smul,Matrix.det_smul,Fintype.card_sum,
    Fintype.card_fin,Finset.mul_sum,inv_pow,← pow_mul]

local instance pair_haar : Measure.IsAddHaarMeasure (volume : Measure Pair) := by
  rw [Measure.volume_eq_prod X X]
  infer_instance

local instance double_haar : Measure.IsAddHaarMeasure (volume : Measure Double) := by
  rw [Measure.volume_eq_prod Pair Pair]
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure Pair) (volume : Measure Pair)

lemma integral_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (f : E → ℂ) (hr : 0 < r) :
    (∫ p, f p) = (r:ℂ) ^ Module.finrank ℝ E * ∫ p, f (r • p) := by
  rw [Measure.integral_comp_smul_of_nonneg _ f r (hR:=hr.le),
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow]
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact (mul_inv_cancel_left₀ (pow_ne_zero _ hn) _).symm

theorem mean_dilate (hr : 0 < r) (g : Test) :
    mean (dilate r g) = (r:ℂ)^2 * mean g := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd : Module.finrank ℝ Pair = 8 := by simp [Pair,Module.finrank_prod,X]
  rw [mean,integral_change _ hr,hd,mean,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [integrand,weight_dilate hr,pair_dilate hr,integrand]
  field_simp

theorem doubleMean_dilate (hr : 0 < r) (t : ℝ) (g : Test) :
    doubleMean (dilate r g) (t*r) = (r:ℂ)^4 * doubleMean g t := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd : Module.finrank ℝ Double = 16 := by simp [Double,Pair,Module.finrank_prod,X]
  unfold doubleMean
  rw [integral_change _ hr,hd,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [Prod.smul_fst,Prod.smul_snd,weight_dilate hr,weight_dilate hr,doubled_dilate hr]
  field_simp

end ChargeLimit.Free
