import XuGap.ActualCommonRNContinuumFields
import XuGap.ActualCommonRNMomentumRegister
import XuGap.ActualCommonRNFieldEquivariance
import XuGap.ActualCommonRNLorentzFieldEquivariance
import XuGap.ActualPrimaryBareFiber
import XuGap.ActualCommonRNPointNonzeroSmear
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} (F:ActualRNContinuumRegister (R:=S.resolution) (Bool×W))
  (Q B:Fin 2→ActualRNDiagonalRegister S.resolution)
  (hS:ActualRNChargeBandLaws (actualRNMomentumRegister S) Q B)
  (T:H→L[ℂ]H) (hInv:∀ v,T (T v)=v) (hAdj:ContinuousLinearMap.adjoint T=T)
  (hComm:∀ k,Commute T (S.resolution.band k))
  (Ω:S.resolution.smooth) (hΩ:‖(Ω:H)‖=1) (hEven:T Ω=Ω)
  (hQ:∀ i k,(Q i).col k*T=(-1:ℂ)•(T*(Q i).col k))
  (hBar:∀ i k,(B i).col k*T=(-1:ℂ)•(T*(B i).col k))
  (hHom:∀ i f k,(F.forward i f).cols k*T=actualRNFieldParityScalar (F.parity i)•(T*(F.forward i f).cols k))

/-- Same assembled physical field register, with the momentum no
longer an independently supplied row: the actual S read determines it. -/
def actualRNSelectedFields : ContinuumFields S.resolution (Bool×W):=
  actualRNContinuumFields F (actualRNMomentumRegister S) Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom

variable (A:ActualOriginalPoincareFiber (L:=L) S) (a:L→*Module.End ℂ W) (z:L)
  (hGround:S.cut 0 Ω=Ω) (hW:∀ g,A.W g Ω=Ω)
  (hz:∀ g,z*g=g*z) (hzP:∀ x:Momentum,A.P z x=x)
  (hzCols:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ k,
    (F.forward (i.1,a z i.2) f).cols k=actualRNFieldParityScalar (F.parity i)•(F.forward i f).cols k)
  (hTranslate:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ x k,
    S.U (splitPosition x)*(F.forward i f).cols k=(F.forward i (actualTestShift x f)).cols k*S.U (splitPosition x))
  (hLor:∀ g i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ k (v:H),
    A.action.transform g ((F.forward i f).act ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩)=
    (F.forward (i.1,a g i.2) (actualShapePush (A.P g) f)).act (A.action.transform g ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩))
  (hOdd:∃ i x j k,F.parity i=true∧S.resolution.band j*(F.point i).B x j k*S.resolution.band k≠0)

include hGround hW hz hzP hzCols hTranslate hLor hOdd in
/-- Literal selected hBare receiver. Actual zero energy and odd point
source imply fixed translations and nonzero compact odd field; actual
spectral read supplies generator, and finite original covariance laws
suffice for full selected fields. No independently assumed hBare. -/
theorem actualRNSelectedBare : ActualPrimaryBareFiber
    (actualRNSelectedFields F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom) A a z where
  fixedTranslation x:=S.fixed_of_ground hGround (splitPosition x)
  fixedLorentz:=hW
  generator j v:=(actualRNMomentumRegister_generator S j).derivative v
  central:=hz
  centralPosition:=hzP
  centralSmear i f hf:=by
    have hc:=actualRNFieldRegister_scalar (F.forward (i.1,a z i.2) f) (F.forward i f)
      (actualRNFieldParityScalar (F.parity i)) (hzCols i f hf)
    change (F.forward (i.1,a z i.2) f).act=if F.parity i then -(F.forward i f).act else (F.forward i f).act
    cases hb:F.parity i
    · simpa only [actualRNFieldParityScalar,hb,Bool.false_eq_true,if_false,one_smul] using hc
    · change (F.forward (i.1,a z i.2) f).act=-(F.forward i f).act
      rw [←neg_one_smul ℂ (F.forward i f).act]
      simpa only [actualRNFieldParityScalar,hb,if_true] using hc
  translateAtom i f hf y v:=actualRNFieldRegister_translate (F.forward i f) (F.forward i (actualTestShift y f)) y (hTranslate i f hf y) v
  transformAtom g i f hf v:=actualRNFieldRegister_lorentz A.action (F.forward i f)
    (F.forward (i.1,a g i.2) (actualShapePush (A.P g) f)) g (hLor g i f hf) v
  oddSmear:=by
    obtain ⟨i,x,j,k,hi,hn⟩:=hOdd
    let G:=actualRNSelectedFields F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom
    have h:actualCanonicalPointBlock G i x j k≠0:=hn
    obtain ⟨f,v,hf,hv⟩:=actualPointBlock_nonzero_imp_smear G i x j k h
    exact ⟨i,f,v,hi,hf,hv⟩

#print axioms XuGap.actualRNSelectedFields
#print axioms XuGap.actualRNSelectedBare
end XuGap
