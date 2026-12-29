import XuGap.ActualCommonRNOriginalHeatOdd
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (C:H→L[ℂ]H)
omit [CompleteSpace H] in
theorem actualRNOriginalOddSandwich (a b d:H→L[ℂ]H)
    (ha:Commute C a) (hd:Commute C d) (hb:C*b= -(b*C)):
    C*(a*b*d)= -(a*b*d*C):=by
  calc
    C*(a*b*d)=((C*a)*b)*d:=by simp only [mul_assoc]
    _=((a*C)*b)*d:=by rw [ha.eq]
    _=(a*(C*b))*d:=by rw [mul_assoc a C b]
    _=(a*(-(b*C)))*d:=by rw [hb]
    _= -(a*b*(C*d)):=by simp only [mul_neg,neg_mul,mul_assoc]
    _= -(a*b*d*C):=by rw [hd.eq,mul_assoc (a*b) d C]
variable [MeasurableSpace X] (μ:Measure X)
 (O:H→L[ℂ]H) (A:X→H→L[ℂ]H) (f:X→ℂ)
 (hSelf:∀ u v:H,⟪C u,v⟫_ℂ=⟪u,C v⟫_ℂ)
 (hOdd:∀ x,C*A x= -(A x*C))
 (hRead:∀ u v:H,⟪u,O v⟫_ℂ=∫ x,f x*⟪u,A x v⟫_ℂ ∂μ)
omit [CompleteSpace H] in
include hSelf hOdd hRead in
/-- The actual positive-time slab is defined by scalar matrix integrals
of literal heat-sandwiched odd point fields. Its parity follows directly
without operator norm-Bochner continuity or a separate field. -/
theorem actualRNOriginalOddWeakSlab:C*O= -(O*C):=by
  ext v
  have hh (u:H):⟪u,C (O v)⟫_ℂ= -⟪u,O (C v)⟫_ℂ:=by
    rw [←hSelf,hRead,hRead,←integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    have hx:=congrArg (fun B:H→L[ℂ]H=>B v) (hOdd x)
    change C (A x v)= -(A x (C v)) at hx
    rw [hSelf,hx,inner_neg_right,mul_neg]
  change C (O v)= -(O (C v))
  apply sub_eq_zero.mp
  have hz:=hh (C (O v)- -(O (C v)))
  rw [←inner_neg_right,←sub_eq_zero,←inner_sub_right] at hz
  exact inner_self_eq_zero.mp hz
#print axioms XuGap.actualRNOriginalOddSandwich
#print axioms XuGap.actualRNOriginalOddWeakSlab
end XuGap
