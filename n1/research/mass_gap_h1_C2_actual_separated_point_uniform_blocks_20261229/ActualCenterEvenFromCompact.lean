import XuGap.ActualCenterEvenBoostPowers67
import XuGap.ActualCenterBandVariation
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (F G B:PointForm S.resolution.pieces)
 (hQTranslate:∀ x y u v,G.read (x+y) (S.translate y u) (S.translate y v)=G.read x u v)
 (hBTranslate:∀ x y u v,B.read (x+y) (S.translate y u) (S.translate y v)=B.read x u v)
 (hQSource:∀ b:ContDiffBump (0:ℝ),Nonempty (ActualCenterOddTimeSource X G b))
 (hBSource:∀ b:ContDiffBump (0:ℝ),Nonempty (ActualCenterOddTimeSource X B b))
 (hFTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (A C D:SpaceTest→Module.End ℂ S.resolution.smooth)
 (hA:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→∀ u v:S.resolution.smooth,⟪(u:H),(A f v:H)⟫_ℂ=∫ y,f y*F.read y u v)
 (hC:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→∀ u v:S.resolution.smooth,⟪(u:H),(C f v:H)⟫_ℂ=∫ y,f y*G.read y u v)
 (hD:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→∀ u v:S.resolution.smooth,⟪(u:H),(D f v:H)⟫_ℂ=∫ y,f y*B.read y u v)
 (hQVar:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→gradedDiff (X.fields.susy.Q 0) (A f) false=C f)
 (hBVar:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→gradedDiff (X.fields.susy.bar 0) (A f) false=D f)
 (j:ℝ)
 (hQBoost:∀ τ:ℝ,0<τ→τ≤1→∃ a:L,
      X.action.momentum a=rapidityMap actualLongitudinalAxis τ∧
      ∀ x u v,G.read x u v=(↑(τ^(j+1/2)):ℂ)*
        G.read (X.action.position a x)
        (X.action.transform a u) (X.action.transform a v))
 (hBBoost:∀ τ:ℝ,0<τ→τ≤1→∃ a:L,
      X.action.momentum a=rapidityMap actualLongitudinalAxis τ∧
      ∀ x u v,B.read x u v=(↑(τ^(j+1/2)):ℂ)*
        B.read (X.action.position a x)
        (X.action.transform a u) (X.action.transform a v))
include hQTranslate hBTranslate hQSource hBSource hFTranslate hA hC hD hQVar hBVar hQBoost hBBoost in
theorem actualCenterEvenBoost_refined6_fromCompact {R:ℝ} (hR:0<R) (χ:CompactTransfer)
    (hn:∀ k∈tsupport χ.f,⟪k,nullChart 0⟫_ℝ≠0) (hsupp:∀ k,χ.test k≠0→‖k‖≤R):
    ∃ C₀:ℝ,0≤C₀∧∀ s L₀:ℝ,0<s→0<L₀→∀ ε:ℝ,0<ε→
      ∀ᶠ E:ℝ in 𝓝[>] 0,
        ‖shellRead χ.test (E*s) (S.moving (physicalPoint F (E*L₀) 0) (E*L₀) 1)‖≤
          (C₀+ε)*E^(j+1)*√L₀*s^(j+1/2):=by
  exact actualCenterEvenBoost_refined6 X F G B hQTranslate hBTranslate hQSource hBSource
    (fun E he=>actualCenterMoving_Q X F G hFTranslate hQTranslate A C hA hC hQVar he.le)
    (fun E he=>actualCenterMoving_bar X F B hFTranslate hBTranslate A D hA hD hBVar he.le)
    j hQBoost hBBoost hR χ hn hsupp
include hQTranslate hBTranslate hQSource hBSource hFTranslate hA hC hD hQVar hBVar hQBoost hBBoost in
theorem actualCenterEvenBoost_coarse7_fromCompact {R D₀:ℝ} (hR:0<R) (hD₀:0<D₀) (χ:CompactTransfer)
    (hn:∀ k∈tsupport χ.f,⟪k,nullChart 0⟫_ℝ≠0) (hsupp:∀ k,χ.test k≠0→‖k‖≤R):
    ∃ C₀:ℝ,0≤C₀∧∀ E s L₀:ℝ,0<E→0<s→0<L₀→E*L₀≤1→s≤D₀*L₀→
      ‖shellRead χ.test (E*s) (S.moving (physicalPoint F (E*L₀) 0) (E*L₀) 1)‖≤
        C₀*(E*L₀)^(j+1)*√(s/L₀):=by
  exact actualCenterEvenBoost_coarse7 X F G B hQTranslate hBTranslate hQSource hBSource
    (fun E he=>actualCenterMoving_Q X F G hFTranslate hQTranslate A C hA hC hQVar he.le)
    (fun E he=>actualCenterMoving_bar X F B hFTranslate hBTranslate A D hA hD hBVar he.le)
    j hQBoost hBBoost hR hD₀ χ hn hsupp
#print axioms XuGap.actualCenterEvenBoost_refined6_fromCompact
#print axioms XuGap.actualCenterEvenBoost_coarse7_fromCompact
end XuGap
