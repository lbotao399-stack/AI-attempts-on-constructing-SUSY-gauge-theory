import XuGap.ActualCommonRNU18Carrier
noncomputable section
open Filter Topology Set MeasureTheory
open scoped BigOperators
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] (S:JointSpectrum H)

/-- Actual U1 original finite source registry: sector is NOT a field.
It is derived from the earlier actual compact-word/ground selection,
constructed fields, spectral momentum and physical selected receiver. -/
structure ActualRNU18Registry (W L:Type) [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] where
  F:ActualRNContinuumRegister (R:=S.resolution) (Bool×W)
  Q:Fin 2→ActualRNDiagonalRegister S.resolution
  B:Fin 2→ActualRNDiagonalRegister S.resolution
  hS:ActualRNChargeBandLaws (actualRNMomentumRegister S) Q B
  T:H→L[ℂ]H
  hInv:∀ v,T (T v)=v
  hAdj:ContinuousLinearMap.adjoint T=T
  hComm:∀ k,Commute T (S.resolution.band k)
  Ω:S.resolution.smooth
  hΩ:‖(Ω:H)‖=1
  hEven:T Ω=Ω
  hQ:∀ i k,(Q i).col k*T=(-1:ℂ)•(T*(Q i).col k)
  hBar:∀ i k,(B i).col k*T=(-1:ℂ)•(T*(B i).col k)
  hHom:∀ i f k,(F.forward i f).cols k*T=actualRNFieldParityScalar (F.parity i)•(T*(F.forward i f).cols k)
  A:ActualOriginalPoincareFiber (L:=L) S
  a:L→*Module.End ℂ W
  z:L
  hBare:ActualPrimaryBareFiber (actualRNSelectedFields F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom) A a z
  w:ℕ→List ((actualRNSelectedFields F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom).fields univ)
  hDense:Dense (↑(Submodule.span ℂ (range (fun n=>((actualRNSelectedFields F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom).word (w n):H)))):Set H)
  hWord:∀ n,S.cut 0 ((actualRNSelectedFields F Q B hS T hInv hAdj hComm Ω hΩ hEven hQ hBar hHom).word (w n))∈Submodule.span ℂ ({(Ω:H)}:Set H)

variable {S} (G:ActualRNU18Registry S W L)

def ActualRNU18Registry.sector : ContinuumSector S L (Bool×W):=
  actualRNU18Sector G.F G.Q G.B G.hS G.T G.hInv G.hAdj G.hComm G.Ω G.hΩ G.hEven G.hQ G.hBar G.hHom G.A G.a G.z G.hBare G.w G.hDense G.hWord

def ActualRNU18Registry.scalar (iχ:Bool×W):ℂ:=actualRNU18Scalar G.F G.Q G.B G.hS G.T G.hInv G.hAdj G.hComm G.Ω G.hΩ G.hEven G.hQ G.hBar G.hHom iχ

theorem ActualRNU18Registry.sameVacuum:G.sector.fields.vacuum=G.Ω:=rfl

theorem ActualRNU18Registry.sameScalar (iχ:Bool×W):
    G.scalar iχ=(G.sector.fields.form iχ).read 0 G.Ω G.Ω:=rfl


variable {I D:Type*} [Fintype I]
/-- The same registry point scalar is nonzero from the exact original
U17 compensated selected ratio source and actual Eq(12) square identity. -/
theorem ActualRNU18Registry.nonzero (iχ:Bool×W) (l:Filter D) [NeBot l]
    (Z u:D→ℝ) (N:I→D→ℝ) (C b d:ℝ) (hC:0<C) (hb:0<b) (hd:0<d)
    (hbound:∀ᶠ j in l,0<Real.exp (-(u j))*Z j∧Real.exp (-(u j))*Z j≤C∧b≤∑ i,Real.exp (-(u j))*N i j)
    (fMass gMass:I→ℝ) (hf:∀ i,0≤fMass i) (hg:∀ i,0≤gMass i)
    (ξP ξA:ℝ) (hSame:ξP=ξA)
    (hlim:∀ i,Tendsto (fun j=>N i j/Z j) l (𝓝 (ξP*(d^8*fMass i*gMass i))))
    (hEq:(G.scalar iχ)^2=(ξA:ℂ)):
    G.scalar iχ≠0:=
  actualRNU18Scalar_nonzero G.F G.Q G.B G.hS G.T G.hInv G.hAdj G.hComm G.Ω G.hΩ G.hEven G.hQ G.hBar G.hHom iχ l Z u N C b d hC hb hd hbound fMass gMass hf hg ξP ξA hSame hlim hEq

#print axioms XuGap.ActualRNU18Registry.nonzero

#print axioms XuGap.ActualRNU18Registry.sector
#print axioms XuGap.ActualRNU18Registry.scalar
#print axioms XuGap.ActualRNU18Registry.sameVacuum
#print axioms XuGap.ActualRNU18Registry.sameScalar
end XuGap
