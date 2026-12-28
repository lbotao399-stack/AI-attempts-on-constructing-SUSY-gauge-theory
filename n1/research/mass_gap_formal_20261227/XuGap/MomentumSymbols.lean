import XuGap.SpectralEnergy
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Bounded symbols for the four infinitesimal translations

At zero scalar frequency the divided difference is defined by the
derivative. Its global bound allows one majorant on all vector measures.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap

def coordinateAxis : Fin 4 → FourMomentum :=
  Fin.cases (1,0) (fun k => (0,EuclideanSpace.single k 1))

def component (j : Fin 4) (p : FourMomentum) : ℝ :=
  (coordinateAxis j).1 * p.1 + ⟪(coordinateAxis j).2,p.2⟫_ℝ

theorem component_zero (p : FourMomentum) : component 0 p = p.1 := by
  simp [component,coordinateAxis]

theorem component_succ (j : Fin 3) (p : FourMomentum) : component j.succ p = p.2 j := by
  simp [component,coordinateAxis,EuclideanSpace.inner_single_left]

theorem component_future (j : Fin 4) (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) :
    ‖component j p‖ ≤ p.1 := by
  induction j using Fin.cases with
  | zero =>
    rw [component_zero, Real.norm_of_nonneg ((norm_nonneg _).trans hp)]
  | succ j =>
    rw [component_succ]
    exact (PiLp.norm_apply_le p.2 j).trans hp

theorem component_continuous (j : Fin 4) : Continuous (component j) := by
  unfold component
  fun_prop

theorem axis_wave (j : Fin 4) (p : FourMomentum) (t : ℝ) :
    translationWave (t • coordinateAxis j) p = timePhase (component j p) t := by
  simp only [translationWave,component,timePhase,Prod.smul_fst, Prod.smul_snd,smul_eq_mul,
    real_inner_smul_left,mul_one,mul_add,mul_assoc]

def momentumSymbol (j : Fin 4) (e : ℝ) (p : FourMomentum) : ℂ :=
  if ‖p.2‖ ≤ p.1 ∧ p.1 ≤ e then ↑(component j p) else 0

theorem momentum_bounded (j : Fin 4) (e : ℝ) : BoundedSymbol (momentumSymbol j e) := by
  refine ⟨?_,max e 0,fun p => ?_⟩
  · exact Measurable.ite ((measurableSet_le measurable_snd.norm measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
      (Complex.continuous_ofReal.comp (component_continuous j)).measurable measurable_const
  · unfold momentumSymbol
    split
    next h =>
      rw [Complex.norm_real]
      exact (component_future j p h.1).trans (h.2.trans (le_max_left _ _))
    · rw [norm_zero]
      exact le_max_right _ _

def phaseSlope (t z : ℝ) : ℂ :=
  if t*z = 0 then Complex.I else (timePhase z t - 1) / ↑(t*z)

theorem phaseSlope_le (t z : ℝ) : ‖phaseSlope t z‖ ≤ 2 := by
  unfold phaseSlope
  split
  · simp
  next h =>
    rw [norm_div,Complex.norm_real,div_le_iff₀ (norm_pos_iff.mpr h)]
    rcases le_total ‖t*z‖ 1 with ha | ha
    · have hb : ‖(↑(t*z) : ℂ) * Complex.I‖ = ‖t*z‖ := by simp
      simpa only [hb,timePhase] using Complex.norm_exp_sub_one_le (hb.le.trans ha)
    · have hb := norm_sub_le (timePhase z t) (1 : ℂ)
      rw [timePhase_norm,norm_one] at hb
      linarith

theorem phaseSlope_limit (z : ℝ) :
    Tendsto (fun t => phaseSlope t z) (𝓝[≠] (0 : ℝ)) (𝓝 Complex.I) := by
  by_cases hz : z = 0
  · subst z
    simp [phaseSlope]
  have hd : HasDerivAt (timePhase z) ((z : ℂ)*Complex.I) 0 := by
    have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (z : ℂ)).mul_const Complex.I).cexp
    unfold timePhase
    simpa using h
  have hl := hd.tendsto_slope_zero.div_const (z : ℂ)
  rw [mul_div_cancel_left₀ _ (show (z : ℂ) ≠ 0 by exact_mod_cast hz)] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp only [phaseSlope,if_neg (mul_ne_zero ht0 hz), zero_add,
    show timePhase z 0 = 1 by simp [timePhase], Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul]
  ring

theorem phaseSlope_bounded (t : ℝ) (j : Fin 4) :
    BoundedSymbol (fun p => phaseSlope t (component j p)) := by
  refine ⟨?_,2,fun p => phaseSlope_le t _⟩
  have hc := (component_continuous j).measurable
  unfold phaseSlope
  apply Measurable.ite (measurableSet_eq_fun (measurable_const.mul hc) measurable_const)
    measurable_const
  have ht : Continuous (fun p => timePhase (component j p) t) := by
    unfold timePhase
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (component_continuous j)) |>.mul continuous_const).cexp
  exact (ht.measurable.sub measurable_const).div
    (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hc))

theorem phaseSlope_mul {t : ℝ} (ht : t ≠ 0) (z : ℝ) :
    phaseSlope t z * (z : ℂ) = ((t : ℂ)⁻¹ * (timePhase z t - 1)) := by
  by_cases hz : z = 0
  · simp [hz,timePhase]
  rw [phaseSlope,if_neg (mul_ne_zero ht hz),Complex.ofReal_mul]
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
  rw [← div_div,div_mul_cancel₀ _ hz',div_eq_inv_mul]

#print axioms XuGap.component_zero
#print axioms XuGap.component_succ
#print axioms XuGap.component_future
#print axioms XuGap.component_continuous
#print axioms XuGap.axis_wave
#print axioms XuGap.momentum_bounded
#print axioms XuGap.phaseSlope_le
#print axioms XuGap.phaseSlope_limit
#print axioms XuGap.phaseSlope_bounded
#print axioms XuGap.phaseSlope_mul

end XuGap
