import XuGap.ActualOriginalPoincareFiber
noncomputable section
open Set Filter Topology
namespace XuGap
variable {H0 H L:Type} [NormedAddCommGroup H0] [InnerProductSpace ℂ H0]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Group L] [TopologicalSpace L]
  {S0:JointSpectrum H0} (T0:ActualOriginalPoincareFiber (L:=L) S0)
  (S:JointSpectrum H) (W:L→H≃ₗᵢ[ℂ]H)

/-- The literal original raw Lorentz data G/P are unchanged on a
constructed physical RN fiber. Only the decomposed actual W and
translation covariance are needed; no second momentum/position choice. -/
def actualOriginalPoincareFiber_sameMetadata
    (hStrong:∀ v:H,Continuous (fun g=>W g v))
    (hOne:∀ v:H,W 1 v=v)
    (hMul:∀ g h v,W (g*h) v=W g (W h v))
    (hCov:∀ g x v,S.U (splitPosition (T0.P g x)) (W g v)=
      W g (S.U (splitPosition x) v)):
    ActualOriginalPoincareFiber (L:=L) S where
  W:=W
  G:=T0.G
  P:=T0.P
  strong:=hStrong
  one:=hOne
  prod:=hMul
  dual:=T0.dual
  covariance:=hCov
  cone:=T0.cone
  mass:=T0.mass
  GOne:=T0.GOne
  GMul:=T0.GMul
  rotation:=T0.rotation
  boost:=T0.boost

#print axioms XuGap.actualOriginalPoincareFiber_sameMetadata
end XuGap
