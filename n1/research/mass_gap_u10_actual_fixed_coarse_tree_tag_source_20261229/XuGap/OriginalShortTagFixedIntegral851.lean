import XuGap.OriginalShortTagFixedCoarse851
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix MeasureTheory
open scoped Matrix BigOperators
variable {a i n r o:Type} [Fintype a] [Fintype i] [Fintype n] [Fintype r] [Fintype o] [DecidableEq i]
omit [Fintype r] [Fintype o] [DecidableEq i] in
theorem originalShortTagWeightMeas851 (Kf:Matrix a a ℝ)(Qr:Matrix n a ℝ)(J:Matrix a i ℝ)
    (B:n→ℝ)(α:ℝ):Measurable (originalShortTagWeight851 Kf Qr J B α):=by
  unfold originalShortTagWeight851
  have :=originalRealQuadraticMeas944 Kf
  fun_prop
/-- Exact same conditional *full* normalized fine law on physical curl
for each fixed actual coarse field B and every measurable physical
curl observable. The constant slice Jacobian cancels. No assumption
of equality of window marginal covariances or independent tag fits. -/
theorem originalShortTagFixedIntegral851
    (Kf:Matrix a a ℝ)(Qr:Matrix n a ℝ)(d1:Matrix o a ℝ)
    (J J':Matrix a i ℝ)(G:Matrix a r ℝ)(L:Matrix r i ℝ)(M:Matrix i i ℝ)
    (hJ:J'*M=J+G*L)(hs:Kf.transpose=Kf)(hK:Kf*G=0)(hQ:Qr*G=0)(hD:d1*G=0)
    (hM:M.det≠0)(B:n→ℝ)(α:ℝ)(F:(o→ℝ)→ℝ)(hF:Measurable F):
    (∫ x:i→ℝ,F (d1.mulVec (J'.mulVec x))*originalShortTagWeight851 Kf Qr J' B α x)/
      (∫ x:i→ℝ,originalShortTagWeight851 Kf Qr J' B α x)=
    (∫ x:i→ℝ,F (d1.mulVec (J.mulVec x))*originalShortTagWeight851 Kf Qr J B α x)/
      (∫ x:i→ℝ,originalShortTagWeight851 Kf Qr J B α x):=by
  let f:=fun x:i→ℝ=>F (d1.mulVec (J'.mulVec x))*originalShortTagWeight851 Kf Qr J' B α x
  let g:=originalShortTagWeight851 Kf Qr J' B α
  have hg:Measurable g:=originalShortTagWeightMeas851 Kf Qr J' B α
  have hf:Measurable f:=by dsimp [f]; exact (hF.comp (by fun_prop)).mul hg
  change (∫ x,f x)/(∫ x,g x)=_
  rw [←originalCommonGaussianRatio944 M hM f g hf.stronglyMeasurable hg.stronglyMeasurable]
  simp_rw [f,g,originalShortTagFixedCoarse851 Kf Qr J J' G L M hJ hs hK hQ B α,
    originalShortTagFixedCurl851 d1 J J' G L M hJ hD]
#print axioms originalShortTagWeightMeas851
#print axioms originalShortTagFixedIntegral851
end
end XuGap.NativeSchwartz
