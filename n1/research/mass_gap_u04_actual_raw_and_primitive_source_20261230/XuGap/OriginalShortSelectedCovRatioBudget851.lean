import XuGap.OriginalShortSelectedRatioResidual851
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix XuGap
open scoped Matrix BigOperators
variable {I:Type*}[Fintype I][DecidableEq I]
/-- Actual E_C=AC−I, with C the symmetrized *same* selected
covariance. Original inverse and one window error suffice. This
pays the required input to the actual ordered (−E_C)^n A ratio
series without replacing the generated covariance. -/
theorem originalShortSelectedCovRatioBudget851
    (A R:Matrix I I ℝ)(hA:A.PosDef)(a e b:ℝ)(ha:0≤a)(he:0≤e)(hb:0≤b)
    (hAr:∀ i,∑ j,|A i j|≤a)(hAc:∀ j,∑ i,|A i j|≤a)
    (hEr:∀ i,∑ j,|(A*R-1) i j|≤e)(hEc:∀ j,∑ i,|(A*R-1) i j|≤e)
    (hBr:∀ i,∑ j,|A⁻¹ i j|≤b)(hBc:∀ j,∑ i,|A⁻¹ i j|≤b):
    let E:=A*((1/2:ℝ)•(R+Rᴴ))-1
    (∀ i,∑ j,|E i j|≤(e+a*e*b)/2)∧(∀ j,∑ i,|E i j|≤(e+a*e*b)/2):=by
  intro E
  have hAdjr:∀ i,∑ j,|((A*R-1)ᴴ) i j|≤e:=by intro i;simpa [Matrix.conjTranspose_apply] using hEc i
  have hAdjc:∀ j,∑ i,|((A*R-1)ᴴ) i j|≤e:=by intro j;simpa [Matrix.conjTranspose_apply] using hEr j
  have hr:=originalRealRowsMul944 (A*(A*R-1)ᴴ) A⁻¹ (a*e) b hb
    (originalRealRowsMul944 A (A*R-1)ᴴ a e he hAr hAdjr) hBr
  have hc:=originalRealColsMul944 (A*(A*R-1)ᴴ) A⁻¹ (a*e) b (mul_nonneg ha he)
    (originalRealColsMul944 A (A*R-1)ᴴ a e ha hAc hAdjc) hBc
  have heq:E=(1/2:ℝ)•((A*R-1)+A*(A*R-1)ᴴ*A⁻¹):=
    originalShortSelectedCovarianceResidual851 A R hA
  let M:Matrix I I ℝ:=A*(A*R-1)ᴴ*A⁻¹
  change (∀ i,∑ j,|M i j|≤a*e*b) at hr
  change (∀ j,∑ i,|M i j|≤a*e*b) at hc
  change E=(1/2:ℝ)•((A*R-1)+M) at heq
  have hpoint (i j:I):|E i j|≤
      (|(A*R-1) i j| + |M i j|)/2:=by
    rw [heq,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(1/2:ℝ)),Matrix.add_apply]
    exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num:0≤(1/2:ℝ))).trans_eq (by ring)
  constructor
  · intro i
    calc
      _≤∑ j,(|(A*R-1) i j| + |M i j|)/2:=Finset.sum_le_sum fun j _=>hpoint i j
      _≤_:=by rw [←Finset.sum_div,Finset.sum_add_distrib];linarith [hEr i,hr i]
  · intro j
    calc
      _≤∑ i,(|(A*R-1) i j| + |M i j|)/2:=Finset.sum_le_sum fun i _=>hpoint i j
      _≤_:=by rw [←Finset.sum_div,Finset.sum_add_distrib];linarith [hEc j,hc j]
#print axioms originalShortSelectedCovRatioBudget851
end
end XuGap.NativeSchwartz
