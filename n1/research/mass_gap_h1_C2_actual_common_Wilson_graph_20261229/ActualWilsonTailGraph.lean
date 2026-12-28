import XuGap.ActualWilsonTailPoint
import XuGap.ActualGraphConverges
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (F:PointForm S.resolution.pieces) (Fn:ℕ→PointForm S.resolution.pieces)
 {C δ:ℝ} {d:ℕ} (hC:0≤C) (hδ:0<δ)
 (W:ℝ→Momentum→S.resolution.smooth→S.resolution.smooth→ℂ)
 (hBound:∀ t:ℝ,0≤t→∀ x u v,‖W t x u v‖≤C*Real.exp (-δ*t)*S.resolution.pieces.p d u*S.resolution.pieces.p d v)
 (hTail:∀ n:ℕ,∀ x u v,(Fn n).read x u v-F.read x u v=
    -(∫ t in Set.Ioi (n:ℝ),W t x u v))
 (hT:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (hTn:∀ n x y u v,(Fn n).read (x+y) (S.translate y u) (S.translate y v)=(Fn n).read x u v)
 (f:TimeTest) (y:Spatial)
 (A B:Module.End ℂ S.resolution.smooth) (An Bn:ℕ→Module.End ℂ S.resolution.smooth)
 (hRead:∀ u v:S.resolution.smooth,⟪(u:H),(A v:H)⟫_ℂ=∫ t:ℝ,f t*F.read ((2*t) • axis 0+spaceVector y) u v)
 (hReadn:∀ (n:ℕ) (u v:S.resolution.smooth),⟪(u:H),(An n v:H)⟫_ℂ=∫ t:ℝ,f t*(Fn n).read ((2*t) • axis 0+spaceVector y) u v)
 (hAdj:∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)
 (hAdjn:∀ (n:ℕ) (u v:S.resolution.smooth),⟪(An n u:H),(v:H)⟫_ℂ=⟪(u:H),(Bn n v:H)⟫_ℂ)
include hC hδ hBound hTail hT hTn hRead hReadn hAdj hAdjn in
theorem actualWilsonTail_graphBound (p n:ℕ) (v:S.resolution.smooth):
    S.resolution.pieces.p p (An n v-A v)≤
      2*(actualCenterTimeRowCost ((actualWilsonTailCost (C:=C) (δ:=δ) n)*2^(2*d)) (2*d) (p+2*d) f*2^(2*d))*
        S.resolution.pieces.p (p+2*d+2) v:=by
  let Fn' :=actualWilsonTailPointForm S F Fn hC hδ W hBound hTail n
  have hK:=actualWilsonTailCost_nonneg hC hδ n
  have hPoly:∀ e:ℝ,0≤e→∀ x:Momentum,‖physicalPoint Fn' e x‖≤
      (actualWilsonTailCost (C:=C) (δ:=δ) n*2^(2*d))*(1+e)^(2*d):=
    fun e he x=>actualPhysicalPoint_bound_fromWeightedRead Fn' hK
      (actualWilsonTail_weighted S F Fn hC hδ W hBound hTail n) he x
  have hTr:∀ x z u v,Fn'.read (x+z) (S.translate z u) (S.translate z v)=Fn'.read x u v:=by
    intro x z u v
    change (Fn n).read (x+z) (S.translate z u) (S.translate z v)-F.read (x+z) (S.translate z u) (S.translate z v)=
      (Fn n).read x u v-F.read x u v
    rw [hTn,hT]
  have hR:∀ u v:S.resolution.smooth,⟪(u:H),((An n-A) v:H)⟫_ℂ=
      ∫ t:ℝ,f t*Fn'.read ((2*t) • axis 0+spaceVector y) u v:=by
    intro u v
    rw [LinearMap.sub_apply,Submodule.coe_sub,inner_sub_right,hReadn,hRead]
    change _=∫ t:ℝ, f t*((Fn n).read ((2*t) • axis 0+spaceVector y) u v-F.read ((2*t) • axis 0+spaceVector y) u v)
    simp_rw [mul_sub]
    have hc:Continuous (fun t:ℝ=>(2*t) • axis 0+spaceVector y):=by fun_prop
    have hI (G:PointForm S.resolution.pieces):Integrable (fun t:ℝ=>f t*G.read ((2*t) • axis 0+spaceVector y) u v):=by
      simpa only [mul_comm] using f.integrable.bdd_mul' ((G.continuous u v).comp hc).aestronglyMeasurable
        (Eventually.of_forall fun t=>G.bound _ u v)
    rw [integral_sub (hI (Fn n)) (hI F)]
  have hA:∀ u v:S.resolution.smooth,⟪((An n-A) u:H),(v:H)⟫_ℂ=⟪(u:H),((Bn n-B) v:H)⟫_ℂ:=by
    intro u v
    simp only [LinearMap.sub_apply,Submodule.coe_sub,inner_sub_left,inner_sub_right,hAdj,hAdjn]
  exact actualOriginalCenterTime_uniformGraph Fn' (by positivity) hPoly hTr f y (An n-A) hR (Bn n-B) hA p v
include hC hδ hBound hTail hT hTn hRead hReadn hAdj hAdjn in
theorem actualWilsonTail_graphConverges:ActualGraphConverges S An A:=by
  intro p v
  refine squeeze_zero (g:=fun n=>2*(actualCenterTimeRowCost ((actualWilsonTailCost (C:=C) (δ:=δ) n)*2^(2*d)) (2*d) (p+2*d) f*2^(2*d))*S.resolution.pieces.p (p+2*d+2) v)
    (fun _=>apply_nonneg _ _) (fun n=>actualWilsonTail_graphBound S F Fn hC hδ W hBound hTail hT hTn f y A B An Bn hRead hReadn hAdj hAdjn p n v) ?_
  unfold actualCenterTimeRowCost
  have h:=actualWilsonTailCost_tendsto (C:=C) hδ
  have hu:=(((h.mul_const (2^(2*d):ℝ)).const_mul (9^(p+2*d)*weightIntegral (volume:Measure ℝ)*blockTest volume (1:ℝ) (p+2*d) f)).mul_const (3^(2*d))).mul_const (2*2^(2*d)*S.resolution.pieces.p (p+2*d+2) v)
  simp only [mul_zero,zero_mul] at hu
  convert hu using 1
  funext n
  ring
#print axioms XuGap.actualWilsonTail_graphBound
#print axioms XuGap.actualWilsonTail_graphConverges
end XuGap
