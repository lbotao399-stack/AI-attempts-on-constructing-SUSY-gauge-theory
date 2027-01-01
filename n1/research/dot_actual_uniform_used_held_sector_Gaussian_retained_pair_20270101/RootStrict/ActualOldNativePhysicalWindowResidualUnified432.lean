import ActualOldNativeSelectedGramBindingUnified432
import OriginalActualPrincipalPathPower851
import Mathlib.Tactic

/-! Literal original (10.18)-(10.19) full physical center windows.
A genuine selected marginal uses its inherited windows, and all
inactive global coordinates are identity-completed in the SAME Gram.
No independent covariance/precision chosen for a component. -/
namespace XuGap.ActualPhysicalWindowResidual851
open Matrix XuGap.Sprint19 ActualSelectedGramWindowBinding851 ActualPrincipalGramSpectral851
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]

structure NativeWindowRoster (G:Type) where
  patch : G→Finset G
  center : ∀ i,i∈patch i

def NativeWindowRoster.index (O:NativeWindowRoster G)(i:G):O.patch i:=⟨i,O.center i⟩

def NativeWindowRoster.embed (O:NativeWindowRoster G)(i:G):O.patch i↪G:=⟨Subtype.val,Subtype.val_injective⟩

def actualLocalGram (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i:G):Matrix (O.patch i) (O.patch i) ℝ:=
  actualWindow (A+u•(1:Matrix G G ℝ)) (O.embed i)

def actualRtilde (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ):Matrix G G ℝ:=
  fun j i=>if hj:j∈O.patch i then (actualLocalGram A O u i)⁻¹ ⟨j,hj⟩ (O.index i) else 0

def actualDefect (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ):Matrix G G ℝ:=
  (A+u•(1:Matrix G G ℝ))*actualRtilde A O u-1

def actualSymCovariance (A:Matrix G G ℝ)(O:NativeWindowRoster G):Matrix G G ℝ:=
  (1/2:ℝ)•(actualRtilde A O 0+(actualRtilde A O 0)ᵀ)

omit [Fintype G] in
theorem actualExteriorColumn (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i j:G)(hj:j∉O.patch i):
    actualRtilde A O u j i=0:=by simp [actualRtilde,hj]

omit [Fintype G] in
theorem actualLocalGramPosDef (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(u:ℝ)(hu:0≤u)(i:G):
    (actualLocalGram A O u i).PosDef:=by
  have h: (A+u•(1:Matrix G G ℝ)).PosDef:=hA.add_posSemidef (Matrix.PosSemidef.one.smul hu)
  exact h.submatrix (O.embed i).injective

theorem actualProductColumn (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i j:G):
    ((A+u•(1:Matrix G G ℝ))*actualRtilde A O u) j i=
       ∑ k:O.patch i,(A+u•(1:Matrix G G ℝ)) j k *
         (actualLocalGram A O u i)⁻¹ k (O.index i):=by
  classical
  rw [Matrix.mul_apply]
  calc
    _=∑ k∈O.patch i,(A+u•(1:Matrix G G ℝ)) j k * actualRtilde A O u k i:=by
      rw [←Finset.sum_subset (Finset.subset_univ _) (fun k _ hk=>by rw [actualExteriorColumn A O u i k hk,mul_zero])]
    _=∑ k:O.patch i,(A+u•(1:Matrix G G ℝ)) j k * actualRtilde A O u k i:=
      Finset.sum_subtype _ (by simp) _
    _=_:=by apply Finset.sum_congr rfl; intro k _; simp [actualRtilde,k.property]

theorem actualWindowDefectInside (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(u:ℝ)(hu:0≤u)(i j:G)(hj:j∈O.patch i):
    actualDefect A O u j i=0:=by
  have h:=actualLocalGramPosDef A hA O u hu i
  have hInv:(actualLocalGram A O u i)*(actualLocalGram A O u i)⁻¹=1:=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)
  have he:=congrArg (fun B:Matrix (O.patch i) (O.patch i) ℝ=>B ⟨j,hj⟩ (O.index i)) hInv
  have hcol:∑ k:O.patch i,(A+u•(1:Matrix G G ℝ)) j k*(actualLocalGram A O u i)⁻¹ k (O.index i)=
      if j=i then 1 else 0:=by
    simpa only [Matrix.mul_apply,Matrix.one_apply,actualLocalGram,actualWindow,
      NativeWindowRoster.embed,NativeWindowRoster.index,Function.Embedding.coeFn_mk,Matrix.submatrix_apply,
      Subtype.mk.injEq] using he
  unfold actualDefect
  rw [Matrix.sub_apply,actualProductColumn,hcol,Matrix.one_apply,sub_self]

theorem actualWindowDefectOutside (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i j:G)(hj:j∉O.patch i):
    actualDefect A O u j i=((A+u•(1:Matrix G G ℝ))*actualRtilde A O u) j i:=by
  have hn:j≠i:=fun h=>hj (by simpa [h] using O.center i)
  simp [actualDefect,hn]

def onePhysicalColumn (A:Matrix G G ℝ)(P:Finset G)(i:G)(hi:i∈P)(x:G):ℝ:=
  if hx:x∈P then (actualWindow A (⟨Subtype.val,Subtype.val_injective⟩ : P↪G))⁻¹
    ⟨x,hx⟩ ⟨i,hi⟩ else 0

omit [Fintype G] in
theorem onePhysicalColumnEq (A:Matrix G G ℝ)(P Q:Finset G)(i:G)(hp:i∈P)(hq:i∈Q)
    (x:G)(h:P=Q):onePhysicalColumn A P i hp x=onePhysicalColumn A Q i hq x:=by
  subst Q
  rfl

omit [Fintype G] in
theorem actualSelectedRtildeEntry (w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hO:∀ i:I,O.patch (w.loc i)=w.patch i)(i:I)(x:G):
    w.entry A i x=actualRtilde (fullSelectedGram w A) O 0 x (w.loc i):=by
  have h1:w.entry A i x=onePhysicalColumn (fullSelectedGram w A) (w.patch i) (w.loc i) (w.center i) x:=by
    unfold Windows.entry Windows.col onePhysicalColumn
    rw [actualGramPrincipal]
    rfl
  have h2:actualRtilde (fullSelectedGram w A) O 0 x (w.loc i)=onePhysicalColumn (fullSelectedGram w A)
       (O.patch (w.loc i)) (w.loc i) (O.center (w.loc i)) x:=by
    unfold actualRtilde actualLocalGram onePhysicalColumn
    simp only [zero_smul,add_zero]
    rfl
  rw [h1,h2]
  exact onePhysicalColumnEq _ _ _ _ _ _ x (hO i).symm

omit [Fintype G] in
theorem actualSelectedCovSubmatrix (w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hO:∀ i:I,O.patch (w.loc i)=w.patch i):
    w.cov A=(actualSymCovariance (fullSelectedGram w A) O).submatrix w.loc w.loc:=by
  ext i j
  unfold Windows.cov actualSymCovariance
  simp only [Matrix.of_apply,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.transpose_apply]
  rw [actualSelectedRtildeEntry w A O hO,actualSelectedRtildeEntry w A O hO]
  ring

end
end XuGap.ActualPhysicalWindowResidual851
#print axioms XuGap.ActualPhysicalWindowResidual851.actualExteriorColumn
#print axioms XuGap.ActualPhysicalWindowResidual851.actualLocalGramPosDef
#print axioms XuGap.ActualPhysicalWindowResidual851.actualProductColumn
#print axioms XuGap.ActualPhysicalWindowResidual851.actualWindowDefectInside
#print axioms XuGap.ActualPhysicalWindowResidual851.actualWindowDefectOutside
#print axioms XuGap.ActualPhysicalWindowResidual851.actualSelectedRtildeEntry
#print axioms XuGap.ActualPhysicalWindowResidual851.actualSelectedCovSubmatrix
