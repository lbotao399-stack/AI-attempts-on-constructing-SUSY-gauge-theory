import XuGap.ActualWilsonCorrectedGraphSource
noncomputable section
open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) {N:ℕ} (c:Fin N→ℝ→ℂ)
 (O:Fin N→PointForm S.resolution.pieces)
 (W:ℝ→Momentum→S.resolution.smooth→S.resolution.smooth→ℂ)
 {C δ:ℝ} {d:ℕ} (hC:0≤C) (hδ:0<δ)
 (hBound:∀ t:ℝ,0≤t→∀ x u v,‖W t x u v‖≤C*Real.exp (-δ*t)*S.resolution.pieces.p d u*S.resolution.pieces.p d v)
 (hc:∀ i (t:ℝ),0≤t→IntervalIntegrable (c i) volume 0 t)
 (hLocal:∀ x u v t,0≤t→IntervalIntegrable (fun r=>W r x u v) volume 0 t)
 (hMeas:∀ x u v,AEStronglyMeasurable (fun r=>W r x u v) (volume.restrict (Ioi (0:ℝ))))
def actualCommonWilsonWord (x:Momentum) (u v:S.resolution.smooth):WilsonWord ℂ where
  n:=N
  c:=c
  O:=fun i=>(O i).read x u v
  R:=fun t=>W t x u v
  local_c:=hc
  local_R:=hLocal x u v
  measurable:=hMeas x u v
  decay:=⟨C*S.resolution.pieces.p d u*S.resolution.pieces.p d v,δ,hδ,
    (eventually_ge_atTop (0:ℝ)).mono fun t ht=>(hBound t ht x u v).trans_eq (by ring)⟩
variable (fp:FinitePart) (F:PointForm S.resolution.pieces) (Fn:ℕ→PointForm S.resolution.pieces)
 (hFn:∀ n:ℕ,∀ x u v,(Fn n).read x u v=
    actualWilsonCorrected (actualCommonWilsonWord S c O W hδ hBound hc hLocal hMeas x u v) fp n)
 (hF:∀ x u v,F.read x u v=
    (actualCommonWilsonWord S c O W hδ hBound hc hLocal hMeas x u v).integrated fp)
 (hT:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (hTn:∀ n x y u v,(Fn n).read (x+y) (S.translate y u) (S.translate y v)=(Fn n).read x u v)
 (f:TimeTest) (y:Spatial)
 (A B:Module.End ℂ S.resolution.smooth) (An Bn:ℕ→Module.End ℂ S.resolution.smooth)
 (hRead:∀ u v:S.resolution.smooth,⟪(u:H),(A v:H)⟫_ℂ=∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y) u v)
 (hReadn:∀ (n:ℕ) (u v:S.resolution.smooth),⟪(u:H),(An n v:H)⟫_ℂ=∫ t:ℝ,f t*(Fn n).read ((2*t) • axis 0+spaceVector y) u v)
 (hAdj:∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)
 (hAdjn:∀ (n:ℕ) (u v:S.resolution.smooth),⟪(An n u:H),(v:H)⟫_ℂ=⟪(u:H),(Bn n v:H)⟫_ℂ)
include hFn hF hT hTn hC hδ hBound hRead hReadn hAdj hAdjn in
theorem actualCommonWilson_graphSource:
    ActualGraphConverges S An A ∧ ActualUniformSeminormRegular S An:=
  actualWilsonCorrected_graphSource S F Fn (actualCommonWilsonWord S c O W hδ hBound hc hLocal hMeas)
    fp hFn hF hT hTn hC hδ hBound f y A B An Bn hRead hReadn hAdj hAdjn
#print axioms XuGap.actualCommonWilsonWord
#print axioms XuGap.actualCommonWilson_graphSource
end XuGap
