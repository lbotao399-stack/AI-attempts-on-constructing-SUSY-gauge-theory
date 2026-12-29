import XuGap.OriginalRNSelectedPoincareCov851
import XuGap.OriginalRNLorentzSeed851
import XuGap.ActualCommonRNOriginalPoincareTyped
namespace XuGap.NativeSchwartz
noncomputable section
open Set Topology
variable {H K L I:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (P0:ActualOriginalPoincareFiber (L:=L) S)
 (T:JointSpectrum K) (W:L→K≃ₗᵢ[ℂ]K)
 (hStrong:∀ v:K,Continuous (fun g=>W g v)) (hOne:∀ v,W 1 v=v)
 (hProd:∀ a b v,W (a*b) v=W a (W b v))
 (g:I→L) (hg:DenseRange g)
 (hPcont:Continuous (fun z:L×Momentum=>P0.P z.1 z.2))
 (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
 (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
 (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
 (hW:∀ i,OriginalRNReadEq851 B R (P0.W (g i):H→L[ℂ]H) (W (g i):K→L[ℂ]K))
 (hU1:∀ i (x:OriginalU06RationalMomentum851),OriginalRNReadEq851 B R
   (S.move (P0.P (g i) (originalU06RationalMomentum851 x)))
   (T.move (P0.P (g i) (originalU06RationalMomentum851 x))))
 (hU2:∀ x:OriginalU06RationalMomentum851,OriginalRNReadEq851 B R
    (S.move (originalU06RationalMomentum851 x)) (T.move (originalU06RationalMomentum851 x)))

include hStrong hg hPcont hMul hP hW hU1 hU2 in
theorem originalRNSelectedPoincareCovariance851 (a:L) (x:Momentum) (v:K):
    T.U (splitPosition (P0.P a x)) (W a v)=W a (T.U (splitPosition x) v):=by
  apply originalRNSelectedPoincareCovAll851 T.motionEquiv T.move_strong W hStrong
    (fun a x=>P0.P a x) hPcont (range g) hg (range originalU06RationalMomentum851)
    originalU06RationalMomentum_dense851 _ a x v
  intro a ha y hy w
  obtain ⟨i,rfl⟩:=ha
  obtain ⟨z,rfl⟩:=hy
  have he:S.move (P0.P (g i) (originalU06RationalMomentum851 z))*(P0.W (g i):H→L[ℂ]H)=
       (P0.W (g i):H→L[ℂ]H)*S.move (originalU06RationalMomentum851 z):=by
    ext t
    exact P0.covariance (g i) (originalU06RationalMomentum851 z) t
  exact congrArg (fun E:K→L[ℂ]K=>E w)
    (originalRNReadProductEq851 B R hMul hP (hU1 i z) (hW i) (hW i) (hU2 z) he)

def originalRNSelectedPoincareActual851:ActualOriginalPoincareFiber (L:=L) T:=
  actualOriginalPoincareFiber_sameMetadata P0 T W hStrong hOne hProd
    (originalRNSelectedPoincareCovariance851 P0 T W hStrong g hg hPcont B R hMul hP hW hU1 hU2)

#print axioms originalRNSelectedPoincareCovariance851
#print axioms originalRNSelectedPoincareActual851
end
end XuGap.NativeSchwartz
