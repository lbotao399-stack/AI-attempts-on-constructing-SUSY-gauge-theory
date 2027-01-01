import MayerRoots.Actual

/-! The same complex marginal uses unscaled covariance with the bounded effective parameter. The integral defining the normalizer transforms identically. -/
namespace XuGap.MovingWindows
noncomputable section
open scoped BigOperators

open Matrix WickJets Filter Topology
open ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
open WindowJets (Geometry near_floor protect)
open WeightedWindows (Both Estimates)
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {N : ℕ} {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {O : NativeWindowRoster G} {τ : G → ℝ} {d : G → G → ℝ}
    {D t R M B C T P H σ L b : ℝ} {U : E → Matrix G G ℝ} {j : E → G → ℝ}
    {A : E → Matrix I I ℝ}

open MagneticGrid (originalJoinedDensity944)

omit [DecidableEq I] in
theorem quadratic (Q : Matrix I I ℝ) (z : I → ℝ) (g : ℝ) (β : ℂ) :
    -β * (originalRealQuadratic944 (g^2 • Q) z : ℂ)/2 =
      -(β*(g:ℂ)^2) * (originalRealQuadratic944 Q z : ℂ)/2 := by
  rw [originalRealQuadratic944,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
    Complex.ofReal_mul,Complex.ofReal_pow,originalRealQuadratic944]
  ring

omit [DecidableEq I] in
theorem partition (Q : Matrix I I ℝ) (g : ℝ) (β : ℂ) :
    originalComplexPartition944 (g^2 • Q) β = originalComplexPartition944 Q (β*(g:ℂ)^2) := by
  unfold originalComplexPartition944
  simp_rw [quadratic]

theorem density (Q : Matrix I I ℝ) (z : I → ℝ) (g : ℝ) (β : ℂ) :
    originalJoinedDensity944 (g^2 • Q) β z = originalJoinedDensity944 Q (β*(g:ℂ)^2) z := by
  rw [originalJoinedDensity944,quadratic,partition]
  rfl

theorem positive {β : ℂ} {g : ℝ} (hb : 0 < β.re) (hg : 0 < g) :
    0 < (β*(g:ℂ)^2).re := by
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  positivity

end
end XuGap.MovingWindows
#print axioms XuGap.MovingWindows.quadratic
#print axioms XuGap.MovingWindows.partition
#print axioms XuGap.MovingWindows.density
#print axioms XuGap.MovingWindows.positive
