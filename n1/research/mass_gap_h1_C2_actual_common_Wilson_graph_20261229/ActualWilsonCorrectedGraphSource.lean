import XuGap.ActualWilsonCorrected
import XuGap.ActualWilsonTailUniform
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (F:PointForm S.resolution.pieces) (Fn:ℕ→PointForm S.resolution.pieces)
 (L:Momentum→S.resolution.smooth→S.resolution.smooth→WilsonWord ℂ)
 (fp:FinitePart)
 (hFn:∀ n:ℕ,∀ x u v,(Fn n).read x u v=actualWilsonCorrected (L x u v) fp n)
 (hF:∀ x u v,F.read x u v=(L x u v).integrated fp)
 (hT:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (hTn:∀ n x y u v,(Fn n).read (x+y) (S.translate y u) (S.translate y v)=(Fn n).read x u v)
 {C δ:ℝ} {d:ℕ} (hC:0≤C) (hδ:0<δ)
 (hBound:∀ t:ℝ,0≤t→∀ x u v,‖(L x u v).R t‖≤C*Real.exp (-δ*t)*S.resolution.pieces.p d u*S.resolution.pieces.p d v)
 (f:TimeTest) (y:Spatial)
 (A B:Module.End ℂ S.resolution.smooth) (An Bn:ℕ→Module.End ℂ S.resolution.smooth)
 (hRead:∀ u v:S.resolution.smooth,⟪(u:H),(A v:H)⟫_ℂ=∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y) u v)
 (hReadn:∀ (n:ℕ) (u v:S.resolution.smooth),⟪(u:H),(An n v:H)⟫_ℂ=∫ t:ℝ,f t*(Fn n).read ((2*t) • axis 0+spaceVector y) u v)
 (hAdj:∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)
 (hAdjn:∀ (n:ℕ) (u v:S.resolution.smooth),⟪(An n u:H),(v:H)⟫_ℂ=⟪(u:H),(Bn n v:H)⟫_ℂ)
include hFn hF hT hTn hC hδ hBound hRead hReadn hAdj hAdjn in
theorem actualWilsonCorrected_graphSource:
    ActualGraphConverges S An A ∧ ActualUniformSeminormRegular S An:=by
  let W (t:ℝ) (x:Momentum) (u v:S.resolution.smooth):ℂ:=(L x u v).R t
  have hT':∀ n:ℕ,∀ x u v,(Fn n).read x u v-F.read x u v= -(∫ t in Set.Ioi (n:ℝ),W t x u v):=by
    intro n x u v
    rw [hFn,hF]
    exact actualWilsonCorrected_tail (L x u v) fp (Nat.cast_nonneg n)
  exact ⟨actualWilsonTail_graphConverges S F Fn hC hδ W hBound hT' hT hTn f y A B An Bn hRead hReadn hAdj hAdjn,
    actualWilsonTail_uniformGraph S F Fn hC hδ W hBound hT' hT hTn f y A B An Bn hRead hReadn hAdj hAdjn⟩
#print axioms XuGap.actualWilsonCorrected_graphSource
end XuGap
