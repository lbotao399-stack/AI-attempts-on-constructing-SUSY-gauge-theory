import VacuumStress.Resolution

/-! Any fixed nonnegative heat time resolves bounded energies. The observed quadratic form has the half-time norm as its exact square root. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointSpectrum H}

def damping (t : ℝ) (p : FourMomentum) : ℂ := Real.exp (-(t * max p.1 0))

def heat (J : JointSpectrum H) (t : ℝ) := J.read (damping t)

theorem damping_bound {t : ℝ} (ht : 0 ≤ t) : BoundedSymbol (damping t) := by
  refine ⟨by unfold damping; fun_prop,1,fun p => ?_⟩
  rw [damping,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht (le_max_right _ _))

def invertBand (t : ℝ) (m : ℕ) (p : FourMomentum) : ℂ :=
  (Real.exp (t * min (max p.1 0) m) : ℂ) * energySymbol m p

theorem inverse_bound {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : BoundedSymbol (invertBand t m) := by
  refine ⟨Measurable.mul (by fun_prop) (energySymbol_bounded m).1,Real.exp (t*m),fun p => ?_⟩
  rw [invertBand,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (energySymbol_unit _ _)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) ht))

theorem heat_band (J : JointSpectrum H) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    J.read (invertBand t m) * heat J t = J.cut m := by
  rw [heat,← J.mul (inverse_bound ht m) (damping_bound ht),JointSpectrum.cut]
  congr 1
  funext p
  by_cases hp : p.1 ≤ m
  · have he : max p.1 0 ≤ (m:ℝ) := max_le hp (Nat.cast_nonneg _)
    simp only [invertBand,damping,min_eq_left he,energySymbol,if_pos hp,mul_one,
      ← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  · simp [invertBand,energySymbol,hp]

theorem heat_resolves (J : JointSpectrum H) {t : ℝ} (ht : 0 ≤ t) :
    resolves J (fun _ => heat J t) :=
  fun m => ⟨_,Eventually.of_forall fun _ => heat_band J ht m⟩

theorem heat_square (J : JointSpectrum H) {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ⟪x,heat J t x⟫_ℂ = ((‖heat J (t/2) x‖^2 : ℝ):ℂ) := by
  have hb := damping_bound (show 0 ≤ t/2 by positivity)
  have hs : (fun p => star (damping (t/2) p)) = damping (t/2) := by
    funext p
    exact Complex.conj_ofReal _
  have hm : (fun p => damping (t/2) p * damping (t/2) p) = damping t := by
    funext p
    simp only [damping,← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  have he := J.starLaw hb x (heat J (t/2) x)
  rw [hs] at he
  change ⟪heat J (t/2) x,heat J (t/2) x⟫_ℂ =
    ⟪x,(J.read (damping (t/2)) * J.read (damping (t/2))) x⟫_ℂ at he
  rw [← J.mul hb hb,hm,inner_self_eq_norm_sq_to_K] at he
  simpa [heat] using he.symm

#print axioms XuGap.VacuumStress.damping
#print axioms XuGap.VacuumStress.heat
#print axioms XuGap.VacuumStress.damping_bound
#print axioms XuGap.VacuumStress.invertBand
#print axioms XuGap.VacuumStress.inverse_bound
#print axioms XuGap.VacuumStress.heat_band
#print axioms XuGap.VacuumStress.heat_resolves
#print axioms XuGap.VacuumStress.heat_square

end XuGap.VacuumStress
