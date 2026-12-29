import XuGap.Sprint19FiniteColumns

/-! Literal original (10.18) projected affine Gram as a full matrix,
and its true same-row principal restrictions (10.19). Crossed rows
are retained regardless of where their other coordinates lie. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open XuGap.Sprint19
variable {I G R:Type*} [DecidableEq G] [Fintype R]

def originalActualFullPrecision944 (w:Windows I G) (A:Rows G R):Matrix G G ℝ:=
  Matrix.of fun x y=>
    (∑ r,w.coeff A r x*w.coeff A r y)+
      if x∉w.active ∧ x=y then 1 else 0

def originalActualFullSource944 (w:Windows I G) (A:Rows G R):G→ℝ:=
  fun x=>∑ r,w.coeff A r x*A.f r

theorem originalActualPrincipalGram944 (w:Windows I G) (A:Rows G R) (i:I):
    w.gram A i=(originalActualFullPrecision944 w A).submatrix
      (fun x:w.patch i=>x.val) (fun y:w.patch i=>y.val):=by
  ext x y
  simp [Windows.gram,originalActualFullPrecision944,Matrix.submatrix_apply,Subtype.ext_iff]

theorem originalActualPrincipalSource944 (w:Windows I G) (A:Rows G R) (i:I):
    w.source A i=fun x:w.patch i=>originalActualFullSource944 w A x.val:=rfl

omit [Fintype R] in
theorem originalActualWindowCoeffInactive944 (w:Windows I G) (A:Rows G R)
    (r:R) (x:G) (h:x∉w.active):w.coeff A r x=0:=by
  simp [Windows.coeff,h]

theorem originalActualFullPrecisionInactive944 (w:Windows I G) (A:Rows G R)
    (x y:G) (h:x∉w.active):
    originalActualFullPrecision944 w A x y=if x=y then 1 else 0:=by
  simp [originalActualFullPrecision944,originalActualWindowCoeffInactive944 w A _ x h,h]

theorem originalActualFullSourceInactive944 (w:Windows I G) (A:Rows G R)
    (x:G) (h:x∉w.active):originalActualFullSource944 w A x=0:=by
  simp [originalActualFullSource944,originalActualWindowCoeffInactive944 w A _ x h]

#print axioms originalActualPrincipalGram944
#print axioms originalActualPrincipalSource944
#print axioms originalActualFullPrecisionInactive944
#print axioms originalActualFullSourceInactive944
end XuGap.MagneticGrid
