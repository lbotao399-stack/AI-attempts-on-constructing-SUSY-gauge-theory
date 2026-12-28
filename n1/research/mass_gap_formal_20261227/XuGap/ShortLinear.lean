import XuGap.InnerRadial

/-!
# Linearity of the full time column across growth estimates

The polynomial exponents on the three terms may differ. Every
summand is compared before taking the norm-convergent sum.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Ω : H} {e : GapScale}
    {D B A : ℝ → H →L[ℂ] H} {m k n : ℕ} {C K L : ℝ}
    {f : TimeTest} {p : Bool} {r : ℝ}

variable (J : JointSpectrum H) (e : GapScale) (hg : J.cut 0 Ω = Ω)
    (h : SliceGrowth D m C) (g : SliceGrowth B k K) (a : SliceGrowth A n L)
    (f : TimeTest) (y : Spatial)

include hg in
theorem JointSpectrum.column_term (w₀ : SliceGrowth D m C) (j : ℕ) :
    Integrable (fun t => f t •
      (J.sliceWave e j t y * D (1+(j:ℝ)) * J.sliceWave e 0 (-t) (-y))) := by
  have w := (J.boostCuts hg e).integrable (w₀.at_position J e y) f j
  simp_rw [J.actual_block e hg] at w
  exact w

theorem JointSpectrum.column_plus (eq : A = D + B) :
    J.timeColumn e hg a f y = J.timeColumn e hg h f y + J.timeColumn e hg g f y := by
  have w := (J.timeColumn_sum e hg h f y).add (J.timeColumn_sum e hg g f y)
  apply (J.timeColumn_sum e hg a f y).unique
  refine w.congr_fun (fun j => ?_)
  simp only [eq,Pi.add_apply,mul_add,add_mul,smul_add]
  exact (integral_add (J.column_term e hg f y h j) (J.column_term e hg f y g j))

theorem JointSpectrum.column_scale (z : ℂ) (eq : A = z • D) :
    J.timeColumn e hg a f y = z • J.timeColumn e hg h f y := by
  apply (J.timeColumn_sum e hg a f y).unique
  refine ((J.timeColumn_sum e hg h f y).const_smul z).congr_fun (fun j => ?_)
  simp only [eq,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,smul_comm _ z,integral_smul]

#print axioms XuGap.JointSpectrum.column_term
#print axioms XuGap.JointSpectrum.column_plus
#print axioms XuGap.JointSpectrum.column_scale

end XuGap
