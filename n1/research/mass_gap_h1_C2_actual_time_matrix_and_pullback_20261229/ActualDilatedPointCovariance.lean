import XuGap.ActualDilatedPointForm
import XuGap.ActualDilatedLorentzAction
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Group L] [TopologicalSpace L]
 {S:JointSpectrum H} (r:ℝ) (hr:0<r)
 (F:PointForm S.resolution.pieces) (c:ℂ)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
include hTranslate in
theorem actualDilatedPointForm_translate (x y:Momentum) (u v:(actualDilatedSpectrum S r hr).resolution.smooth):
    (actualDilatedPointForm S r hr F c).read (x+y) ((actualDilatedSpectrum S r hr).translate y u) ((actualDilatedSpectrum S r hr).translate y v)=
      (actualDilatedPointForm S r hr F c).read x u v:=by
  let E:=actualDilatedCoreEquiv S r hr
  have h (w:(actualDilatedSpectrum S r hr).resolution.smooth):
      E.symm ((actualDilatedSpectrum S r hr).translate y w)=S.translate (r • y) (E.symm w):=by
    apply Subtype.ext
    change (actualDilatedSpectrum S r hr).move y w=S.move (r • y) w
    rw [actualDilatedSpectrum_move]
  change c*F.read (r • (x+y)) (E.symm ((actualDilatedSpectrum S r hr).translate y u))
      (E.symm ((actualDilatedSpectrum S r hr).translate y v))=c*F.read (r • x) (E.symm u) (E.symm v)
  rw [smul_add,h,h,hTranslate]
variable (A:LorentzAction S L) (a:L) (z:ℂ)
 (hEigen:∀ x u v,F.read x u v=z*F.read (A.position a x) (A.transform a u) (A.transform a v))
include hEigen in
theorem actualDilatedPointForm_eigen (x:Momentum) (u v:(actualDilatedSpectrum S r hr).resolution.smooth):
    (actualDilatedPointForm S r hr F c).read x u v=z*(actualDilatedPointForm S r hr F c).read (A.position a x)
      ((actualDilatedLorentzAction A r hr).transform a u) ((actualDilatedLorentzAction A r hr).transform a v):=by
  let E:=actualDilatedCoreEquiv S r hr
  have h (w:(actualDilatedSpectrum S r hr).resolution.smooth):
      E.symm ((actualDilatedLorentzAction A r hr).transform a w)=A.transform a (E.symm w):=Subtype.ext rfl
  change c*F.read (r • x) (E.symm u) (E.symm v)=z*(c*F.read (r • A.position a x)
    (E.symm ((actualDilatedLorentzAction A r hr).transform a u)) (E.symm ((actualDilatedLorentzAction A r hr).transform a v)))
  rw [h,h,hEigen,←map_smul]
  ring
#print axioms XuGap.actualDilatedPointForm_translate
#print axioms XuGap.actualDilatedPointForm_eigen
end XuGap
