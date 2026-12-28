import XuGap.ActualCenterEvenShell
import XuGap.ActualEvenBoostPowers67
import XuGap.ActualCenterOddBoostPowers57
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
 (hQRead:∀ E:ℝ,∀ he:0<E,∀ x:Momentum,bandAct (X.fields.susy.cutQ X.energy he.le 0) false
   (S.moving (physicalPoint F E 0) E 1 x)=descentPhase • S.moving (physicalPoint G E 0) E 1 x)
 (hBRead:∀ E:ℝ,∀ he:0<E,∀ x:Momentum,bandAct (X.fields.susy.cutBar X.energy he.le 0) false
   (S.moving (physicalPoint F E 0) E 1 x)=descentPhase • S.moving (physicalPoint B E 0) E 1 x)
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
include hQTranslate hBTranslate hQSource hBSource hQRead hBRead hQBoost hBBoost in
theorem actualCenterEvenBoost_refined6 {R:ℝ} (hR:0<R) (χ:CompactTransfer)
    (hn:∀ k∈tsupport χ.f,⟪k,nullChart 0⟫_ℝ≠0) (hsupp:∀ k,χ.test k≠0→‖k‖≤R):
    ∃ C₀:ℝ,0≤C₀∧∀ s L₀:ℝ,0<s→0<L₀→∀ ε:ℝ,0<ε→
      ∀ᶠ E:ℝ in 𝓝[>] 0,
        ‖shellRead χ.test (E*s) (S.moving (physicalPoint F (E*L₀) 0) (E*L₀) 1)‖≤
          (C₀+ε)*E^(j+1)*√L₀*s^(j+1/2):=by
  obtain ⟨d,hd,hs'⟩:=patch_divide χ (nullChart 0) hn
  obtain ⟨C,hC,hq⟩:=actualCenterOddBoost_refined5 X G hQTranslate hQSource (j+1/2) hQBoost hR d (fun k hk=>hsupp _ (hs' k hk))
  obtain ⟨D,hD,hb⟩:=actualCenterOddBoost_refined5 X B hBTranslate hBSource (j+1/2) hBBoost hR d (fun k hk=>hsupp _ (hs' k hk))
  refine ⟨2*(C+D),by positivity,fun s L₀ hs hL ε hε=>?_⟩
  filter_upwards [self_mem_nhdsWithin,hq s L₀ hs hL (ε/4) (by positivity),hb s L₀ hs hL (ε/4) (by positivity)] with E hE hq' hb'
  have he:0<E:=hE
  have h:=actualCenterEven_shell X (E:=E*L₀) (mul_pos he hL) F G B (hQRead _ (mul_pos he hL)) (hBRead _ (mul_pos he hL)) (θ:=E*s) (mul_pos he hs)
    χ.test d hd _ _ hq' hb'
  refine h.trans_eq ?_
  rw [show ((C+ε/4)*(E*s)^(j+1/2+1)+(D+ε/4)*(E*s)^(j+1/2+1))=
      (C+D+ε/2)*(E*s)^(j+1/2+1) by ring]
  calc
    _ = 2*(C+D+ε/2)*(√(E*L₀)*(E*s)^(j+1/2+1)/(E*s)):=by ring
    _ = _:=by rw [actualRefined_even_power he hs hL];ring
include hQTranslate hBTranslate hQSource hBSource hQRead hBRead hQBoost hBBoost in
theorem actualCenterEvenBoost_coarse7 {R D₀:ℝ} (hR:0<R) (hD₀:0<D₀) (χ:CompactTransfer)
    (hn:∀ k∈tsupport χ.f,⟪k,nullChart 0⟫_ℝ≠0) (hsupp:∀ k,χ.test k≠0→‖k‖≤R):
    ∃ C₀:ℝ,0≤C₀∧∀ E s L₀:ℝ,0<E→0<s→0<L₀→E*L₀≤1→s≤D₀*L₀→
      ‖shellRead χ.test (E*s) (S.moving (physicalPoint F (E*L₀) 0) (E*L₀) 1)‖≤
        C₀*(E*L₀)^(j+1)*√(s/L₀):=by
  obtain ⟨d,hd,hs'⟩:=patch_divide χ (nullChart 0) hn
  obtain ⟨C,hC,hq⟩:=actualCenterOddBoost_coarse7 X G hQTranslate hQSource (j+1/2) hQBoost hR hD₀ d (fun k hk=>hsupp _ (hs' k hk))
  obtain ⟨D,hD,hb⟩:=actualCenterOddBoost_coarse7 X B hBTranslate hBSource (j+1/2) hBBoost hR hD₀ d (fun k hk=>hsupp _ (hs' k hk))
  refine ⟨2*(C+D),by positivity,fun E s L₀ hE hs hL hsmall hsl=>?_⟩
  have h:=actualCenterEven_shell X (E:=E*L₀) (mul_pos hE hL) F G B (hQRead _ (mul_pos hE hL)) (hBRead _ (mul_pos hE hL)) (θ:=E*s) (mul_pos hE hs)
    χ.test d hd _ _ (hq E s L₀ hE hs hL hsmall hsl) (hb E s L₀ hE hs hL hsmall hsl)
  have hratio:(E*s)/(E*L₀)=s/L₀:=by field_simp;ring
  refine h.trans_eq ?_
  rw [show (C * (E*L₀)^(j+1/2+1)*(s/L₀)^((3:ℝ)/2)+D*(E*L₀)^(j+1/2+1)*(s/L₀)^((3:ℝ)/2))=
    (C+D)*(E*L₀)^(j+1/2+1)*(s/L₀)^((3:ℝ)/2) by ring,←hratio]
  rw [show 2*√(E*L₀)*((C+D)*(E*L₀)^(j+1/2+1)*((E*s)/(E*L₀))^((3:ℝ)/2))=
     2*(√(E*L₀)*((C+D)*(E*L₀)^(j+1/2+1)*((E*s)/(E*L₀))^((3:ℝ)/2))) by ring,
     even_power (mul_pos hE hL) (mul_pos hE hs) (C+D) j,
     hratio]
  field_simp
  ring
#print axioms XuGap.actualCenterEvenBoost_refined6
#print axioms XuGap.actualCenterEvenBoost_coarse7
end XuGap
