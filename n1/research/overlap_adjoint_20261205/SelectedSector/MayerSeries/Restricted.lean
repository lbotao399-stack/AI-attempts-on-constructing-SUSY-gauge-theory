import MayerSeries.AbsoluteIntegral

/-! Absolute convergence and termwise integration under each inherited marginal, including overlapping endpoints. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.Operator
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  {A : Matrix G G ℝ} {O : NativeWindowRoster G} {j : G → ℝ} {β : ℂ} {g K : ℝ}
  {loc : I ↪ G}
open ActualPrincipalGramSpectral851 (actualWindow)

theorem restricted (a : All A O j β g loc K) {h : (I → ℝ) → ℂ}
    (ht : MemLp h (4/3) (originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹)) :
    let ν := originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹
    let F := fun t z => term A O j β g loc t z * h z
    let f := fun z => Complex.exp (∑' q, ratioExponent A O j β g loc z q) * h z
    Summable (fun t => ∫ z, ‖F t z‖ ∂ν) ∧ Integrable f ν ∧
      HasSum (fun t => ∫ z, F t z ∂ν) (∫ z, f z ∂ν) := by
  letI := countable (G:=G) (I:=I)
  have w := absolute a zero_le_one ht
  simp only [one_pow,one_mul] at w
  refine ⟨w.2.1,exchange w.1 w.2.1 ?_⟩
  exact fun z => (expansion (exponents a z) (mayers a z)).mul_right (h z)

theorem all_agree (a : All A O j β g loc K) (z : I → ℝ) :
    HasSum (fun t => term A O j β g loc t z)
      (Complex.exp (∑' q, ratioExponent A O j β g loc z q)) :=
  expansion (exponents a z) (mayers a z)

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.restricted
#print axioms XuGap.MayerSeries.all_agree
