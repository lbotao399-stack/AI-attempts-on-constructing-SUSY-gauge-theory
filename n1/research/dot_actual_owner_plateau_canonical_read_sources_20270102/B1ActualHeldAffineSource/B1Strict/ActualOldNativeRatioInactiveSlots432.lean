import ActualOldNativeGaussianInactiveIdentity432
import ActualOldNativeRatioOccurrenceCore432
/-! Exact active-column support of original ratio quantities: inactive
full columns carry identity, actual source and mean zero, and the
actual selected covariance residual has zero inactive row/column.
No deletion from the literal intermediate ordered roster. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
open scoped Matrix BigOperators
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]
theorem actualOldNativeFullSelectedSourceInactive432(w:Windows I G)(A:Rows G R)
    (x:G)(hx:x∉w.active):fullSelectedSource w A x=0:=by
  simp [fullSelectedSource,Windows.coeff,hx]
theorem actualOldNativeFullSelectedMeanInactive432(w:Windows I G)(A:Rows G R)
    (hG:(fullSelectedGram w A).PosDef)(O:NativeWindowRoster G)
    (x:G)(hx:x∉w.active):actualFullMean (fullSelectedGram w A) O (fullSelectedSource w A) x=0:=by
  unfold actualFullMean
  rw [Matrix.neg_mulVec,Pi.neg_apply,Matrix.mulVec, dotProduct]
  have he(y:G):(actualRtilde (fullSelectedGram w A) O 0)ᵀ x y=(1:Matrix G G ℝ) x y:=by
    rw [Matrix.transpose_apply,(actualOldNativeSelectedRtildeInactive432 w A hG O x hx y).2]
    simp [Matrix.one_apply,eq_comm]
  simp only [he]
  change -(∑y:G,(1:Matrix G G ℝ) x y*fullSelectedSource w A y)=0
  have hv:∑y:G,(1:Matrix G G ℝ) x y*fullSelectedSource w A y=fullSelectedSource w A x:=by
    simp [Matrix.one_apply]
  rw [hv,actualOldNativeFullSelectedSourceInactive432 w A x hx,neg_zero]
theorem actualOldNativeRatioResidualInactive432(w:Windows I G)(A:Rows G R)
    (hG:(fullSelectedGram w A).PosDef)(O:NativeWindowRoster G)
    (x:G)(hx:x∉w.active)(y:G):
    ((fullSelectedGram w A)*actualSymCovariance (fullSelectedGram w A) O-1) x y=0∧
    ((fullSelectedGram w A)*actualSymCovariance (fullSelectedGram w A) O-1) y x=0:=by
  let G0:=fullSelectedGram w A
  let C:=actualSymCovariance G0 O
  have hGr(z:G):G0 x z=(1:Matrix G G ℝ) x z:=(actualOldNativeSelectedGramInactive432 w A x hx z).1
  have hGc(z:G):G0 z x=(1:Matrix G G ℝ) z x:=(actualOldNativeSelectedGramInactive432 w A x hx z).2
  have hCr(z:G):C x z=(1:Matrix G G ℝ) x z:=(actualOldNativeSelectedSymCovInactive432 w A hG O x hx z).1
  have hCc(z:G):C z x=(1:Matrix G G ℝ) z x:=(actualOldNativeSelectedSymCovInactive432 w A hG O x hx z).2
  change (G0*C-1) x y=0∧(G0*C-1) y x=0
  have he:(G0*C) x y=C x y:=by
    calc
      _=((1:Matrix G G ℝ)*C) x y:=by simp only [Matrix.mul_apply,hGr]
      _=_:=by rw [Matrix.one_mul]
  have he':(G0*C) y x=G0 y x:=by
    calc
      _=(G0*(1:Matrix G G ℝ)) y x:=by simp only [Matrix.mul_apply,hCc]
      _=_:=by rw [Matrix.mul_one]
  constructor
  · rw [Matrix.sub_apply,he,hCr,sub_self]
  · rw [Matrix.sub_apply,he',hGc,sub_self]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFullSelectedSourceInactive432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFullSelectedMeanInactive432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioResidualInactive432
