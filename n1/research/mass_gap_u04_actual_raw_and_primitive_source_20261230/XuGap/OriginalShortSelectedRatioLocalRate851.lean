import XuGap.OriginalShortSelectedRatioJets851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {I:Type*}[Fintype I]
/-- The actual generated E_C=AC−I and its fixed-chart derivatives
are finite-window matrices even when their comparison proof uses
the full precision inverse. Thus the actual finite radius, together
with its unweighted exp(-c r) residual bound, buys the spatial decay
at a decreased positive rate without making the full inverse an
actual read. -/
theorem originalShortActualFiniteResidualRate851
    (E:Matrix I I ℝ)(d:I→I→ℝ)(r D ρ c C:ℝ)(hr:0≤r)(hρ:0≤ρ)(hC:0≤C)
    (hRate:ρ*D≤c/2)
    (hSupp:∀ i j,D*r<d i j→E i j=0)
    (hRow:∀ i,∑ j,|E i j|≤C*Real.exp (-c*r))
    (hCol:∀ j,∑ i,|E i j|≤C*Real.exp (-c*r)):
    (∀ i,∑ j,|E i j| * Real.exp (ρ*d i j)≤C*Real.exp (-c*r/2))∧
    (∀ j,∑ i,|E i j| * Real.exp (ρ*d i j)≤C*Real.exp (-c*r/2)):=by
  have hpoint(i j:I):|E i j| * Real.exp (ρ*d i j)≤
      |E i j| * Real.exp (ρ*D*r):=by
    by_cases h:D*r<d i j
    · rw [hSupp i j h,abs_zero,zero_mul,zero_mul]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      have h' :=mul_le_mul_of_nonneg_left (le_of_not_gt h) hρ
      simpa [mul_assoc] using h'
  have hExp:(C*Real.exp (-c*r))*Real.exp (ρ*D*r)≤C*Real.exp (-c*r/2):=by
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_right hRate hr
    nlinarith only [hh]
  constructor
  · intro i
    calc
      _≤∑ j,|E i j| * Real.exp (ρ*D*r):=Finset.sum_le_sum fun j _=>hpoint i j
      _≤_:=by rw [←Finset.sum_mul];exact (mul_le_mul_of_nonneg_right (hRow i) (Real.exp_nonneg _)).trans hExp
  · intro j
    calc
      _≤∑ i,|E i j| * Real.exp (ρ*D*r):=Finset.sum_le_sum fun i _=>hpoint i j
      _≤_:=by rw [←Finset.sum_mul];exact (mul_le_mul_of_nonneg_right (hCol j) (Real.exp_nonneg _)).trans hExp
#print axioms originalShortActualFiniteResidualRate851
end
end XuGap.NativeSchwartz
