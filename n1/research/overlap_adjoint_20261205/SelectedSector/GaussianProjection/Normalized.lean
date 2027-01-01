import GeneratedRatios.Actual

/-! The scalar density underlying the actual normalized measure at unit inverse temperature. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}

def normalized (Q : Matrix G G ℝ) (z : G → ℝ) : ℝ :=
  Real.exp (-originalRealQuadratic944 Q z/2) / originalGaussianPartition944 Q

theorem positive (p : Q.PosDef) (z : G → ℝ) : 0 < normalized Q z :=
  div_pos (Real.exp_pos _) (originalGaussianPartitionPositive944 _ p)

omit [DecidableEq G] in
theorem measurable (Q : Matrix G G ℝ) : Measurable (normalized Q) := by
  have e := originalRealQuadraticMeas944 Q
  unfold normalized
  fun_prop

theorem unit (Q : Matrix G G ℝ) (z : G → ℝ) :
    originalJoinedDensity944 Q 1 z = (normalized Q z : ℂ) := by
  simpa only [one_pow,one_smul,inv_one,Complex.ofReal_one,normalized] using
    GeneratedRatios.real_density Q (g:=1) zero_lt_one z

theorem density (p : Q.PosDef) :
    originalGaussianMeasure944 Q = volume.withDensity (fun z => ENNReal.ofReal (normalized Q z)) := by
  have h := GeneratedRatios.real_measure p (g:=1) zero_lt_one
  simp only [one_pow,one_smul,inv_one,Complex.ofReal_one,unit,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (positive p _)] at h
  exact h.symm

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.normalized
#print axioms XuGap.GaussianProjection.positive
#print axioms XuGap.GaussianProjection.measurable
#print axioms XuGap.GaussianProjection.unit
#print axioms XuGap.GaussianProjection.density
