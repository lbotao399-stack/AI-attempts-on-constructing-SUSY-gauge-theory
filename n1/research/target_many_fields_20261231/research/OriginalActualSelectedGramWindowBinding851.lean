import OriginalActualFullIncidentNativeCombined432
import OriginalActualPrincipalGramSpectral851
import Mathlib.Tactic

/-! Original Sprint19 selected Rows/Windows binding. The actual finite
Gaussian columns in the reviewed full incident theorem are principal
compressions of ONE selected identity-completed full Gram, not
independently chosen local inverse matrices. -/
namespace XuGap.ActualSelectedGramWindowBinding851
open XuGap.Sprint19 Matrix
open ActualPrincipalGramSpectral851
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]

def fullSelectedGram (w:Windows I G)(A:Rows G R):Matrix G G ℝ:=
  fun x y=>(∑ r:R,w.coeff A r x*w.coeff A r y)+
     if x∉w.active ∧ x=y then 1 else 0

def fullSelectedSource (w:Windows I G)(A:Rows G R):G→ℝ:=
  fun x=>∑ r:R,w.coeff A r x*A.f r

def windowEmbedding (w:Windows I G)(i:I):(w.patch i)↪G:=
  ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype G] in
theorem actualGramPrincipal (w:Windows I G)(A:Rows G R)(i:I):
    w.gram A i=actualWindow (fullSelectedGram w A) (windowEmbedding w i):=by
  ext x y
  simp [Windows.gram,actualWindow,fullSelectedGram,windowEmbedding]

omit [Fintype G] in
theorem actualSourceRestriction (w:Windows I G)(A:Rows G R)(i:I)(x:w.patch i):
    w.source A i x=fullSelectedSource w A x:=rfl

omit [Fintype G] in
theorem actualOriginalGramBounds (w:Windows I G)(A:Rows G R)(m M:ℝ)
    (hL:(fullSelectedGram w A -m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-fullSelectedGram w A).PosSemidef)(i:I):
    (w.gram A i-m•(1:Matrix (w.patch i) (w.patch i) ℝ)).PosSemidef ∧
    (M•(1:Matrix (w.patch i) (w.patch i) ℝ)-w.gram A i).PosSemidef:=by
  rw [actualGramPrincipal]
  exact actualPrincipalBounds _ _ m M hL hU

omit [Fintype G] in
theorem actualOriginalGramPosDef (w:Windows I G)(A:Rows G R)(m M:ℝ)(hm:0<m)
    (hL:(fullSelectedGram w A -m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-fullSelectedGram w A).PosSemidef)(i:I):
    (w.gram A i).PosDef:=by
  have h:=actualOriginalGramBounds w A m M hL hU i
  have hD:=Matrix.PosDef.posSemidef_add h.1 ((Matrix.PosDef.one (n:=w.patch i) (R:=ℝ)).smul hm)
  simpa only [sub_add_cancel] using hD

omit [Fintype G] in
theorem actualOriginalColumnSolve (w:Windows I G)(A:Rows G R)(m M:ℝ)(hm:0<m)
    (hL:(fullSelectedGram w A -m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-fullSelectedGram w A).PosSemidef)(i:I)(x:w.patch i):
    ∑ y:w.patch i,(w.gram A i) x y*w.col A i y=
      if x=w.origin i then 1 else 0:=by
  have h:=actualOriginalGramPosDef w A m M hm hL hU i
  have hInv: w.gram A i*(w.gram A i)⁻¹=1:=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)
  have eq:=congrArg (fun B:Matrix (w.patch i) (w.patch i) ℝ=>B x (w.origin i)) hInv
  simpa only [Matrix.mul_apply,Matrix.one_apply,Windows.col] using eq

omit [Fintype G] in
theorem actualOriginalResolventPowers (w:Windows I G)(A:Rows G R)(m M u:ℝ)
    (hm:0<m)(hM:m<M)(hu:0≤u)
    (hL:(fullSelectedGram w A -m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-fullSelectedGram w A).PosSemidef)(i:I)(n:ℕ):
    ‖actualResolventDefect (w.gram A i) M u ^ n‖≤((M-m)/M)^n:=by
  letI:Nonempty (w.patch i):=⟨w.origin i⟩
  rw [actualGramPrincipal]
  exact actualPrincipalSpectralPowers _ _ m M u hm hM hu hL hU n

end
end XuGap.ActualSelectedGramWindowBinding851
#print axioms XuGap.ActualSelectedGramWindowBinding851.actualGramPrincipal
#print axioms XuGap.ActualSelectedGramWindowBinding851.actualSourceRestriction
#print axioms XuGap.ActualSelectedGramWindowBinding851.actualOriginalGramBounds
#print axioms XuGap.ActualSelectedGramWindowBinding851.actualOriginalGramPosDef
#print axioms XuGap.ActualSelectedGramWindowBinding851.actualOriginalColumnSolve
#print axioms XuGap.ActualSelectedGramWindowBinding851.actualOriginalResolventPowers
