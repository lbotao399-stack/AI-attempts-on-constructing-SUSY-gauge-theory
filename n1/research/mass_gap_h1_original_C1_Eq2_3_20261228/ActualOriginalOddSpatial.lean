import XuGap.ActualLocalRowFar
import XuGap.ActualSpatialPairLocal
import XuGap.ActualCoreCompressionNoConstant
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (A B:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)
 (hA:ActualSeminormRegular S A) (hB:ActualSeminormRegular S B)
 {r:ℝ}
 (hLA:A∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 (hLB:B∈actualLocalLinearRow X.fields (closedBall (0:Momentum) r) true)
 {E:ℝ} (he:0<E)
include hAdj hA hB hLA hLB in
theorem actualOriginalOdd_spatial :
    ∃ C:ℝ,0≤C∧∀ F:H→L[ℂ] H,‖F‖≤1→S.cut E*F=F→
      ∀ g:Spatial→ℂ,Continuous g→Integrable g→Integrable (fun x=>‖g x‖^2)→∀ v:H,
        ‖∫ y,g y • (actualSpatialOdd S A y (X.energy.core he.le (F v)):H)‖^2≤
        C*‖v‖^2*(volume.real (closedBall (0:Spatial) (6*r))*∫ x,‖g x‖^2):=by
  obtain ⟨n,hn⟩:=exists_nat_gt (max E 0)
  have hn':0<n:=by exact_mod_cast (le_max_right E 0).trans_lt hn
  have hE:E≤n:=(le_max_left E 0).trans hn.le
  obtain ⟨m,M,hM,ha⟩:=ActualSeminormRegular.shift_bound S hA
  obtain ⟨k,N,hN,hb⟩:=ActualSeminormRegular.shift_bound S hB
  let M':=M*(1+(n:ℝ))^m
  let N':=N*(1+(n:ℝ))^k
  have hm:0≤M':=by unfold M';positivity
  have hn0:0≤N':=by unfold N';positivity
  refine ⟨M'^2+N'^2,by positivity,fun F hF _hCut g hgc hg hg2 v=>?_⟩
  let P: H→ₗ[ℂ] S.resolution.smooth:=(X.energy.core he.le).comp F.toLinearMap
  have hBound (q:ℕ) (C:ℝ) (hC:0≤C) (D:Module.End ℂ S.resolution.smooth)
      (h:∀ x:Momentum,∀ u:S.resolution.smooth,‖S.shiftCore x D u‖≤C*S.resolution.pieces.p q u)
      (x:Spatial) (u:H):‖actualSpatialOdd S D x (P u)‖≤C*(1+(n:ℝ))^q*‖u‖:=by
    change ‖S.shiftCore (spaceVector x) D (X.energy.core he.le (F u))‖≤_
    exact (h (spaceVector x) _).trans ((mul_le_mul_of_nonneg_left ((actualSmoothCut_seminorm S hn' hE q (F u)).trans
      (mul_le_mul_of_nonneg_left ((F.le_of_opNorm_le hF u).trans_eq (one_mul _)) (by positivity))) hC).trans_eq (by ring))
  have hAdj' (x:Spatial) (u v:S.resolution.smooth):
      ⟪(actualSpatialOdd S A x u:H),(v:H)⟫_ℂ=⟪(u:H),(actualSpatialOdd S B x v:H)⟫_ℂ:=
    actualShiftCore_formal S A B hAdj (spaceVector x) u v
  have hContA (u:H):Continuous (fun x:Spatial=>(actualSpatialOdd S A x (P u):H)):=
    (ActualSeminormRegular.shift_cont S hA (P u)).comp spaceVector.continuous
  have hContB (u:H):Continuous (fun x:Spatial=>(actualSpatialOdd S B x (P u):H)):=
    (ActualSeminormRegular.shift_cont S hB (P u)).comp spaceVector.continuous
  have hLoc (x y:Spatial) (h:6*r<‖y-x‖):
      actualSpatialOdd S B x*actualSpatialOdd S A y+actualSpatialOdd S A y*actualSpatialOdd S B x=0:=
    actualSpatialPair_local X A B hLA hLB h
  let O:=actualGeneralOddBand (fun x=>actualSpatialOdd S A x) (fun x=>actualSpatialOdd S B x) P hAdj' hm hn0
    (hBound m M hM A ha) (hBound k N hN B hb) hContA hContB hLoc
  have hAnti (x y:Spatial) (u:H):‖⟪O.A x u,O.A y u⟫_ℂ+⟪O.B y u,O.B x u⟫_ℂ‖≤(M'^2+N'^2)*‖u‖^2:=by
    refine (norm_add_le _ _).trans ?_
    have ha':‖⟪O.A x u,O.A y u⟫_ℂ‖≤M'^2*‖u‖^2:=
      (norm_inner_le_norm _ _).trans ((mul_le_mul
        ((O.A x).le_of_opNorm_le (O.boundA x) u) ((O.A y).le_of_opNorm_le (O.boundA y) u)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hb':‖⟪O.B y u,O.B x u⟫_ℂ‖≤N'^2*‖u‖^2:=
      (norm_inner_le_norm _ _).trans ((mul_le_mul
        ((O.B y).le_of_opNorm_le (O.boundB y) u) ((O.B x).le_of_opNorm_le (O.boundB x) u)
        (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact (add_le_add ha' hb').trans_eq (by ring)
  exact O.spatial_refined (by positivity) hAnti hgc hg hg2 v
#print axioms XuGap.actualOriginalOdd_spatial
end XuGap
