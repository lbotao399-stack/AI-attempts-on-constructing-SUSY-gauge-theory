import XuGap.ActualCenterEvenShell
import XuGap.ActualEvenBoostPowers67
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
theorem actualDilated_evenPower {r E s L₀:ℝ} (hr:0<r) (hE:0<E) (hs:0<s) (hL:0<L₀) (d j C:ℝ):
    2*√(E*L₀)*(r^(-(d+1/2))*C*(r*(E*L₀))^(j+1/2+1)*(s/L₀)^((3:ℝ)/2))/(E*s)
    =2*C*r^(-d)*(r*(E*L₀))^(j+1)*√(s/L₀):=by
  have hEL:0<E*L₀:=mul_pos hE hL
  rw [Real.mul_rpow hr.le hEL.le,Real.mul_rpow hr.le hEL.le]
  have hpower:r^(-(d+1/2))*r^(j+1/2+1)=r^(-d)*r^(j+1):=by
    rw [←Real.rpow_add hr,←Real.rpow_add hr]
    congr 1
    ring
  calc
    _ = r^(-(d+1/2))*r^(j+1/2+1)*(2*√(E*L₀)*(C*(E*L₀)^(j+1/2+1)*(s/L₀)^((3:ℝ)/2))/(E*s)):=by ring
    _ = r^(-d)*r^(j+1)*(2*C*(E*L₀)^(j+1)*√(s/L₀)):=by
      rw [hpower]
      congr 1
      have hh:(E*s)/(E*L₀)=s/L₀:=by field_simp;ring
      rw [←hh,show 2*√(E*L₀)*(C*(E*L₀)^(j+1/2+1)*((E*s)/(E*L₀))^((3:ℝ)/2))=
        2*(√(E*L₀)*(C*(E*L₀)^(j+1/2+1)*((E*s)/(E*L₀))^((3:ℝ)/2))) by ring,
        even_power hEL (mul_pos hE hs) C j,hh]
      field_simp
      ring
    _ = _:=by ring
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (F G B:PointForm S.resolution.pieces)
 (hQRead:∀ E:ℝ,∀ he:0<E,∀ x:Momentum,bandAct (X.fields.susy.cutQ X.energy he.le 0) false
   (S.moving (physicalPoint F E 0) E 1 x)=descentPhase • S.moving (physicalPoint G E 0) E 1 x)
 (hBRead:∀ E:ℝ,∀ he:0<E,∀ x:Momentum,bandAct (X.fields.susy.cutBar X.energy he.le 0) false
   (S.moving (physicalPoint F E 0) E 1 x)=descentPhase • S.moving (physicalPoint B E 0) E 1 x)
include hQRead hBRead in
theorem actualCenterEven_scaledCoarse7 {r E s L₀:ℝ} (hr:0<r) (hE:0<E) (hs:0<s) (hL:0<L₀)
    (d j C₁ C₂:ℝ) (χ:CompactTransfer) (f:𝓢(Momentum,ℂ)) (hf:∀ k,f k*(⟪k,nullChart 0⟫_ℝ:ℂ)=χ.test k)
    (hOddQ:
      ‖shellRead f (E*s) (S.moving (physicalPoint G (E*L₀) 0) (E*L₀) 1)‖≤
        r^(-(d+1/2))*C₁*(r*(E*L₀))^(j+1/2+1)*(s/L₀)^((3:ℝ)/2))
    (hOddB:
      ‖shellRead f (E*s) (S.moving (physicalPoint B (E*L₀) 0) (E*L₀) 1)‖≤
        r^(-(d+1/2))*C₂*(r*(E*L₀))^(j+1/2+1)*(s/L₀)^((3:ℝ)/2)):
    ‖shellRead χ.test (E*s) (S.moving (physicalPoint F (E*L₀) 0) (E*L₀) 1)‖≤
      2*(C₁+C₂)*r^(-d)*(r*(E*L₀))^(j+1)*√(s/L₀):=by
  have hh:=actualCenterEven_shell X (E:=E*L₀) (mul_pos hE hL) F G B (hQRead _ (mul_pos hE hL))
    (hBRead _ (mul_pos hE hL)) (θ:=E*s) (mul_pos hE hs) χ.test f hf _ _ hOddQ hOddB
  refine hh.trans_eq ?_
  rw [show r^(-(d+1/2))*C₁*(r*(E*L₀))^(j+1/2+1)*(s/L₀)^((3:ℝ)/2)+
      r^(-(d+1/2))*C₂*(r*(E*L₀))^(j+1/2+1)*(s/L₀)^((3:ℝ)/2)=
      r^(-(d+1/2))*(C₁+C₂)*(r*(E*L₀))^(j+1/2+1)*(s/L₀)^((3:ℝ)/2) by ring,
      actualDilated_evenPower hr hE hs hL]
#print axioms XuGap.actualDilated_evenPower
#print axioms XuGap.actualCenterEven_scaledCoarse7
end XuGap
