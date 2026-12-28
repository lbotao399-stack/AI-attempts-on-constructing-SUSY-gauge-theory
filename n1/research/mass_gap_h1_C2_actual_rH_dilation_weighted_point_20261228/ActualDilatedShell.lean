import XuGap.ActualDilatedSpectrum
import XuGap.RealCutoff
import XuGap.BoostPatch
import XuGap.KernelDivision
import XuGap.PhysicalBand
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
theorem actualDilatedWave (r:ℝ) (x p:FourMomentum):
    translationWave x (actualDilateMomentum r p)=translationWave (actualDilateMomentum r x) p:=by
  unfold translationWave actualDilateMomentum
  dsimp only
  rw [real_inner_smul_left,real_inner_smul_right]
  congr 1
  ring
theorem actualDilated_split (r:ℝ) (x:Momentum):
    splitPosition (r • x)=actualDilateMomentum r (splitPosition x):=rfl
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H) (r:ℝ) (hr:0<r)
theorem actualDilatedSpectrum_move (x:Momentum):
    (actualDilatedSpectrum S r hr).move x=S.move (r • x):=by
  change S.read (translationWave (splitPosition x)∘actualDilateMomentum r)=S.read (translationWave (splitPosition (r • x)))
  congr 1
  funext p
  change translationWave (splitPosition x) (actualDilateMomentum r p)=translationWave (splitPosition (r • x)) p
  rw [actualDilatedWave,actualDilated_split]
variable [CompleteSpace H]
 (F:PointForm S.resolution.pieces) (G:PointForm (actualDilatedSpectrum S r hr).resolution.pieces)
 (c:ℂ)
 (hPoint:∀ e:ℝ,physicalPoint G e 0=c • physicalPoint F (e/r) 0)
include hPoint in
theorem actualDilated_centerShell {e θ:ℝ} (hθ:0<θ) (f:𝓢(Momentum,ℂ)):
    shellRead f (r*θ) ((actualDilatedSpectrum S r hr).moving (physicalPoint G (r*e) 0) (r*e) 1)=
      c • shellRead f θ (S.moving (physicalPoint F e 0) e 1):=by
  unfold shellRead
  have h (x:Momentum):
      (actualDilatedSpectrum S r hr).moving (physicalPoint G (r*e) 0) (r*e) 1 (shellShift (r*θ) x)=
        c • S.moving (physicalPoint F e 0) e 1 (shellShift θ x):=by
    unfold JointSpectrum.moving
    rw [one_smul,one_smul,hPoint,actualDilatedSpectrum_cut S r hr,show r*e/r=e by field_simp]
    rw [S.transport_apply,(actualDilatedSpectrum S r hr).transport_apply,actualDilatedSpectrum_move S r hr,actualDilatedSpectrum_move S r hr,
      show r • shellShift (r*θ) x=shellShift θ x by rw [shellShift_apply,shellShift_apply,smul_smul]; congr 1;field_simp;ring]
    rw [smul_neg,show r • shellShift (r*θ) x=shellShift θ x by rw [shellShift_apply,shellShift_apply,smul_smul];congr 1;field_simp;ring]
    simp [compressed,mul_smul_comm,smul_mul_assoc]
  simp_rw [h,smul_comm _ c]
  rw [integral_smul]
#print axioms XuGap.actualDilatedWave
#print axioms XuGap.actualDilated_split
#print axioms XuGap.actualDilatedSpectrum_move
#print axioms XuGap.actualDilated_centerShell
end XuGap
