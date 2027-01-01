import MayerSeries.Insertion

/-! Finite selections as elements of the countable powerset series. Both product and price use the same subtype injection. -/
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

def term (A : Matrix G G ℝ) (O : NativeWindowRoster G) (j : G → ℝ)
    (β : ℂ) (g : ℝ) (loc : I ↪ G) (t : Finset (RatioLabel G I)) (z : I → ℝ) :=
  ∏ q ∈ t, (Complex.exp (ratioExponent A O j β g loc z q) - 1)

def charge (A : Matrix G G ℝ) (O : NativeWindowRoster G) (j : G → ℝ)
    (β : ℂ) (g : ℝ) (loc : I ↪ G) (K : ℝ) (t : Finset (RatioLabel G I)) :=
  ∏ q ∈ t, Real.exp (2+8*K) * ratioPrice A O j β g loc q

omit [Fintype I] [DecidableEq I] in
theorem nonnegative (t : Finset (RatioLabel G I)) : 0 ≤ charge A O j β g loc K t :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)

theorem valued (a : All A O j β g loc K) (t : Finset (RatioLabel G I)) :
    let ν := originalGaussianMeasure944 (actualWindow (actualSymCovariance A O) loc)⁻¹
    MemLp (term A O j β g loc t) 4 ν ∧ eLpNorm (term A O j β g loc t) 4 ν ≤
      ENNReal.ofReal (charge A O j β g loc K t) := by
  let lab : t ↪ RatioLabel G I := Function.Embedding.subtype (· ∈ t)
  have v := (a lab).2
  unfold term charge
  simp_rw [← Finset.prod_coe_sort t]
  exact v

theorem charged (a : All A O j β g loc K) :
    Summable (charge A O j β g loc K) ∧
    (∑' t, charge A O j β g loc K t) ≤ Real.exp
      (Real.exp (2+8*K) * (Fintype.card I * (1/(2*K)/16))) := by
  have u := prices a
  have v := subsets (fun q => mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))
    (u.1.mul_left (Real.exp (2+8*K)))
  refine ⟨v.1,v.2.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left u.2 (Real.exp_nonneg _)

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.term
#print axioms XuGap.MayerSeries.charge
#print axioms XuGap.MayerSeries.nonnegative
#print axioms XuGap.MayerSeries.valued
#print axioms XuGap.MayerSeries.charged
