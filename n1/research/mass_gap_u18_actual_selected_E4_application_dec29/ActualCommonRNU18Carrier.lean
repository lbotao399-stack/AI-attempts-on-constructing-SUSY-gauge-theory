import XuGap.ActualCommonRNSelectedGood
import XuGap.NativePairActualSelectedScalarLimit947
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace
namespace XuGap
set_option maxHeartbeats 3000000
set_option hygiene false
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
local notation "F₀"=>actualRNSelectedFields F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom
variable (A:ActualOriginalPoincareFiber (L:=L) S) (a:L→*Module.End ℂ W) (z:L)
  (hBare:ActualPrimaryBareFiber F₀ A a z)
  (w:ℕ→List ((F₀).fields univ))
  (hDense:Dense (↑(Submodule.span ℂ (range (fun n=>((F₀).word (w n):H)))):Set H))
  (hWord:∀ n,S.cut 0 ((F₀).word (w n))∈Submodule.span ℂ ({(Ω:H)}:Set H))

/-- Actual U1 selected receiver: no freely supplied H1 ContinuumSector.
The literal assembled fields use the same spectral momentum register,
original hBare finite columns and true Eq12 ground/word selection. -/
def actualRNU18Sector : ContinuumSector S L (Bool×W):=
  (actualRNSelectedGood F₀ A a z hBare w hDense hWord).sector

/-- The same selected state, fields and original spectrum are preserved. -/
theorem actualRNU18Sector_fields :
    (actualRNU18Sector F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom A a z hBare w hDense hWord).fields=F₀:=rfl

theorem actualRNU18Sector_vacuum :
    (actualRNU18Sector F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom A a z hBare w hDense hWord).fields.vacuum=Ω:=rfl

/-- Actual physical selected chiral read, not an arbitrary theorem scalar. -/
def actualRNU18Scalar (iχ:Bool×W):ℂ:=((F₀).form iχ).read 0 Ω Ω

variable {I D:Type*} [Fintype I]
omit [AddCommGroup W] [Module ℂ W] in
/-- Original fixed-roster selected numerator/denominator positivity and
actual same selected point v²=ξ_A force the exact point v nonzero. -/
theorem actualRNU18Scalar_nonzero (iχ:Bool×W) (l:Filter D) [NeBot l]
    (Z u:D→ℝ) (N:I→D→ℝ) (C b d:ℝ) (hC:0<C) (hb:0<b) (hd:0<d)
    (hbound:∀ᶠ j in l,0<Real.exp (-(u j))*Z j∧Real.exp (-(u j))*Z j≤C∧b≤∑ i,Real.exp (-(u j))*N i j)
    (fMass gMass:I→ℝ) (hf:∀ i,0≤fMass i) (hg:∀ i,0≤gMass i)
    (ξP ξA:ℝ) (hSame:ξP=ξA)
    (hlim:∀ i,Tendsto (fun j=>N i j/Z j) l (𝓝 (ξP*(d^8*fMass i*gMass i))))
    (hEq:(actualRNU18Scalar F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom iχ)^2=(ξA:ℂ)):
    actualRNU18Scalar F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom iχ≠0:=by
  have hPos:0<ξA:=(NativePairActualSelectedScalarLimit947.actual_selected_scalar_lower l Z u N C b d hC hb hd hbound fMass gMass hf hg ξP ξA hSame hlim).2.2
  intro hZero
  rw [hZero,zero_pow (by decide:2≠0)] at hEq
  exact hPos.ne' (Complex.ofReal_eq_zero.mp hEq.symm)

#print axioms XuGap.actualRNU18Sector
#print axioms XuGap.actualRNU18Sector_fields
#print axioms XuGap.actualRNU18Sector_vacuum
#print axioms XuGap.actualRNU18Scalar
#print axioms XuGap.actualRNU18Scalar_nonzero
end XuGap
