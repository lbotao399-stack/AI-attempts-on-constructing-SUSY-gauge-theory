import XuGap.OriginalMarkedSelectedCovariance944
import ActualOldNativePhysicalWindowDecayUnified432
import Mathlib.Tactic

/-! Actual original (10.19)-(10.20) symmetrized window covariance.
The complete selected full Gram and actual window inverse residual
give the marginal positivity and cap; not a principal precision block.
The actual original (12.9) Gaussian uses this precise C,Q. -/
namespace XuGap.ActualSelectedCovarianceDerived851
open Matrix XuGap.Sprint19 ActualSelectedGramWindowBinding851
 ActualPhysicalWindowResidual851 ActualRowColQuadratic851 ActualPrincipalGramSpectral851
 ActualPhysicalWindowDecay851
open scoped BigOperators
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]

omit [Fintype G] in
theorem actualPositiveFromFloor (A:Matrix G G ℝ)(m:ℝ)(hm:0<m)
    (h:(A-m•(1:Matrix G G ℝ)).PosSemidef):A.PosDef:=by
  have hp:=Matrix.PosDef.posSemidef_add h ((Matrix.PosDef.one (n:=G) (R:=ℝ)).smul hm)
  simpa only [sub_add_cancel] using hp

theorem actualWindowErrorIdentity (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G):
    A⁻¹*actualDefect A O 0=actualRtilde A O 0-A⁻¹:=by
  have hInv:A⁻¹*A=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  unfold actualDefect
  rw [zero_smul,add_zero,Matrix.mul_sub,←Matrix.mul_assoc,hInv,Matrix.one_mul,Matrix.mul_one]

theorem actualSymErrorIdentity (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G):
    actualSymCovariance A O-A⁻¹=(1/2:ℝ)•(A⁻¹*actualDefect A O 0+(A⁻¹*actualDefect A O 0)ᵀ):=by
  have hS:(A⁻¹)ᵀ=A⁻¹:=by
    have h:=hA.inv.1
    ext i j
    have hh:=congrArg (fun X:Matrix G G ℝ=>X i j) h
    simpa [Matrix.conjTranspose_apply] using hh
  rw [actualWindowErrorIdentity A hA O]
  unfold actualSymCovariance
  ext i j
  have hh:=congrArg (fun X:Matrix G G ℝ=>X i j) hS
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.transpose_apply] at *
  rw [hh]
  ring

omit [Fintype G] [DecidableEq G] in
theorem actualSymHermitian (A:Matrix G G ℝ):((1/2:ℝ)•(A+Aᵀ)).IsHermitian:=by
  change ((1/2:ℝ)•(A+Aᵀ))ᴴ=(1/2:ℝ)•(A+Aᵀ)
  ext i j
  simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,add_comm]
  ring

theorem actualCovarianceFullBounds (A:Matrix G G ℝ)(m M K ε:ℝ)
    (hm:0<m)(hM:m<M)(hK:0≤K)(hε:0≤ε)
    (hL:(A-m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-A).PosSemidef)
    (O:NativeWindowRoster G)
    (hR:rowCap A⁻¹ K)(hC:colCap A⁻¹ K)
    (hER:rowCap (actualDefect A O 0) ε)(hEC:colCap (actualDefect A O 0) ε)
    (hsmall:K*ε≤1/(2*M)):
    (actualSymCovariance A O-(1/(2*M):ℝ)•(1:Matrix G G ℝ)).PosSemidef ∧
    ((K+K*ε)•(1:Matrix G G ℝ)-actualSymCovariance A O).PosSemidef:=by
  have hMp:0<M:=hm.trans hM
  have hA:=actualPositiveFromFloor A m hm hL
  have hInv:A⁻¹*A=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hLow: (A⁻¹-M⁻¹•(1:Matrix G G ℝ)).PosSemidef:=
    XuGap.originalCovariancePrecisionFloor944 A A⁻¹ hMp hA.inv hInv hU
  have hHigh:= (actualSymmetricRowColBounds A⁻¹ K hA.inv.1 hR hC).1
  let F:=A⁻¹*actualDefect A O 0
  let D:=(1/2:ℝ)•(F+Fᵀ)
  have hD: D.IsHermitian:=actualSymHermitian F
  have hFR:rowCap F (K*ε):=actualAbsRowMul _ _ K ε hK hε hR hER
  have hFC:colCap F (K*ε):=actualAbsColMul _ _ K ε hK hε hC hEC
  have hDR:rowCap D (K*ε):=actualSymRowCap _ _ hFR hFC
  have hDC:colCap D (K*ε):=actualSymColCap _ _ hFR hFC
  have hDb:=actualSymmetricRowColBounds D (K*ε) hD hDR hDC
  have he:actualSymCovariance A O-A⁻¹=D:=actualSymErrorIdentity A hA O
  have hc:actualSymCovariance A O=A⁻¹+D:=by rw [←he]; abel
  have hf:0≤M⁻¹-K*ε-1/(2*M):=by
    have hM2:M⁻¹=2*(1/(2*M)):=by field_simp
    linarith
  have hConst:((M⁻¹-K*ε-1/(2*M))•(1:Matrix G G ℝ)).PosSemidef:=Matrix.PosSemidef.one.smul hf
  have hP: ((A⁻¹-M⁻¹•(1:Matrix G G ℝ))+(D+(K*ε)•(1:Matrix G G ℝ))+
         (M⁻¹-K*ε-1/(2*M))•(1:Matrix G G ℝ)).PosSemidef:= (hLow.add hDb.2).add hConst
  have he1: (A⁻¹-M⁻¹•(1:Matrix G G ℝ))+(D+(K*ε)•(1:Matrix G G ℝ))+
      (M⁻¹-K*ε-1/(2*M))•(1:Matrix G G ℝ)=actualSymCovariance A O-(1/(2*M):ℝ)•(1:Matrix G G ℝ):=by
    rw [hc]
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  have hP2: ((K•(1:Matrix G G ℝ)-A⁻¹)+((K*ε)•(1:Matrix G G ℝ)-D)).PosSemidef:= hHigh.add hDb.1
  have he2: (K•(1:Matrix G G ℝ)-A⁻¹)+((K*ε)•(1:Matrix G G ℝ)-D)=
      (K+K*ε)•(1:Matrix G G ℝ)-actualSymCovariance A O:=by
    rw [hc]
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  exact ⟨he1 ▸ hP,he2 ▸ hP2⟩

variable [Fintype I][DecidableEq I]

theorem actualOriginalCovarianceDerived (w:Windows I G)(RowsA:Rows G R)(O:NativeWindowRoster G)
    (hO:∀ i:I,O.patch (w.loc i)=w.patch i)
    (m M K ε y:ℝ)(hm:0<m)(hM:m<M)(hK:0≤K)(hε:0≤ε)(hy:0<y)
    (hL:(fullSelectedGram w RowsA-m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-fullSelectedGram w RowsA).PosSemidef)
    (hR:rowCap (fullSelectedGram w RowsA)⁻¹ K)(hC:colCap (fullSelectedGram w RowsA)⁻¹ K)
    (hER:rowCap (actualDefect (fullSelectedGram w RowsA) O 0) ε)
    (hEC:colCap (actualDefect (fullSelectedGram w RowsA) O 0) ε)
    (hsmall:K*ε≤1/(2*M)):
    let C:=w.cov RowsA
    let Q:=y⁻¹•C⁻¹
    C.PosDef ∧ Q.PosDef ∧ (y•Q)*C=1 ∧
      ((K+K*ε)•(1:Matrix I I ℝ)-C).PosSemidef:=by
  have hh:=actualCovarianceFullBounds _ m M K ε hm hM hK hε hL hU O hR hC hER hEC hsmall
  have hP:=actualPrincipalBounds (actualSymCovariance (fullSelectedGram w RowsA) O) w.loc
    (1/(2*M)) (K+K*ε) hh.1 hh.2
  rw [←show w.cov RowsA=actualWindow (actualSymCovariance (fullSelectedGram w RowsA) O) w.loc from actualSelectedCovSubmatrix w RowsA O hO] at hP
  let C:=w.cov RowsA
  have hCpd:C.PosDef:=by
    have hpos:0<1/(2*M):=by have hMp:=hm.trans hM; positivity
    exact actualPositiveFromFloor C _ hpos hP.1
  have hCQ:(y•(y⁻¹•C⁻¹))*C=1:=by
    rw [smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hCpd.isUnit)
  exact ⟨hCpd,hCpd.inv.smul (inv_pos.mpr hy),hCQ,hP.2⟩

end
end XuGap.ActualSelectedCovarianceDerived851
#print axioms XuGap.ActualSelectedCovarianceDerived851.actualPositiveFromFloor
#print axioms XuGap.ActualSelectedCovarianceDerived851.actualWindowErrorIdentity
#print axioms XuGap.ActualSelectedCovarianceDerived851.actualSymErrorIdentity
#print axioms XuGap.ActualSelectedCovarianceDerived851.actualSymHermitian
#print axioms XuGap.ActualSelectedCovarianceDerived851.actualCovarianceFullBounds
#print axioms XuGap.ActualSelectedCovarianceDerived851.actualOriginalCovarianceDerived
