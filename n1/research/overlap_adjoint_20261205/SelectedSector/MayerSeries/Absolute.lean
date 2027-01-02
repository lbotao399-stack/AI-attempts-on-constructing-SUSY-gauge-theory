import MayerSeries.Mass

/-! Absolute convergence at every Gaussian argument. The bound uses both endpoint occurrences even for a closed pair. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Operator
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {A : Matrix G G ℝ} {O : NativeWindowRoster G} {j : G → ℝ} {β : ℂ} {g K : ℝ}
  {loc : I ↪ G}

omit [Fintype G] [DecidableEq G] [DecidableEq I] in
theorem positions (z : I → ℝ) (q : RatioLabel G I) :
    1 + ((ratioEndpoints q).map (fun i => (z i)^2)).sum ≤ 1 + 2 * (∑ i, (z i)^2) := by
  have h (k : I) : (z k)^2 ≤ ∑ i, (z i)^2 :=
    Finset.single_le_sum (f := fun i => (z i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  cases q with
  | linear i =>
    simp only [ratioEndpoints,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    linarith [h i,sq_nonneg (z i)]
  | quadratic i j _ _ =>
    simp only [ratioEndpoints,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    linarith [h i,h j]

theorem exponents (a : All A O j β g loc K) (z : I → ℝ) :
    Summable (fun q => ratioExponent A O j β g loc z q) := by
  refine ((prices a).1.mul_right (1 + 2 * ∑ i, (z i)^2)).of_norm_bounded fun q => ?_
  have h : 0 ≤ ratioPrice A O j β g loc q := Real.sqrt_nonneg _
  refine (actualRatioExponent_bound _ _ _ _ _ _ z q).trans ?_
  apply (mul_le_mul_of_nonneg_left (positions z q) (sq_nonneg _)).trans
  exact mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right h (price a q))
    (by positivity)

theorem mayers (a : All A O j β g loc K) (z : I → ℝ) :
    Summable (fun q => Complex.exp (ratioExponent A O j β g loc z q) - 1) := by
  refine ((prices a).1.mul_right (Real.exp (2*(1+2*∑ i, (z i)^2)))).of_norm_bounded fun q => ?_
  refine (actualRatioEnvelope_pointwise _ _ _ _ _ _ q (price a q) z).trans ?_
  rw [actualRatioEnvelope,actualEndpointQuadratic]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left (positions z q)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (price a q)) (by positivity)

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.positions
#print axioms XuGap.MayerSeries.exponents
#print axioms XuGap.MayerSeries.mayers
