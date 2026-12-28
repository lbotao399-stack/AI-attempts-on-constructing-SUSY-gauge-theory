import XuGap.ActualNativeColorReality
import XuGap.ActualNativePhysicalSignDefect
namespace XuGap.ActualNativePhysicalSignReality
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativeColorReality XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeQColor XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeAxisOrder XuGap.ActualMagneticSignedPaths XuGap.ActualNativeBandSignHaar
open XuGap.ActualMagneticTransportedConvolution

theorem matrixGridPath_real (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hU:∀ x a i j,star (U x a i j)=U x a i j)
    (x:ActualNativeTorusWeight.Site n) (l:List Step) (i j:Fin 3):
    star (matrixGridPath n U x l i j)=matrixGridPath n U x l i j:=by
  induction l generalizing x i j with
  | nil=>by_cases hij:i=j <;> simp [matrixGridPath,Matrix.one_apply,hij]
  | cons a l ih=>
      simp only [matrixGridPath,Matrix.mul_apply]
      change (starRingEnd ℂ) (∑ k, U x a i k * matrixGridPath n U (torusShift n x (stepVector a)) l k j)=_
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      change star (U x a i k * matrixGridPath n U (torusShift n x (stepVector a)) l k j)=_
      rw [star_mul,hU,ih,mul_comm]

theorem matrixOrderTransport_real (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hU:∀ x a i j,star (U x a i j)=U x a i j)
    (x:ActualNativeTorusWeight.Site n) (r:HIndex) (i j:Fin 3):
    star (matrixOrderTransport n U x r i j)=matrixOrderTransport n U x r i j:=by
  unfold matrixOrderTransport
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,star_mul,map_sum,
    matrixGridPath_real n U hU]
  norm_num [Complex.star_def]
  ring_nf
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  exact matrixGridPath_real n U hU x _ i j

theorem physicalOrderTransport_spinJ (n:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hU:∀ x a i j,star (U x a i j)=U x a i j)
    (x:ActualNativeTorusWeight.Site n) (r:HIndex) (u:SC):
    colorJ (physicalOrderTransport n U x r u)=physicalOrderTransport n U x r (colorJ u):=by
  rw [physicalOrderTransport_color]
  exact colorLift_spinJ _ (matrixOrderTransport_real n U hU x r) u

theorem physicalSignKernel_spinJ (n:ℕ) [NeZero n] (k:ℕ)
    (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hU:∀ x a i j,star (U x a i j)=U x a i j)
    (hN:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (x y:ActualNativeTorusWeight.Site n) (u:SC):
    colorJ (physicalSignKernel n k U x y u)=physicalSignKernel n k U x y (colorJ u):=by
  let f (r:HIndex):COp:=if torusShift n x r=y then QColor k r*physicalOrderTransport n U x r else 0
  have hs:Summable f:=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun r=>?_) (QColor_summable k)
    unfold f
    split
    · exact (norm_mul_le _ _).trans (by
        exact mul_le_of_le_one_right (norm_nonneg _) (physicalOrderTransport_norm n U hN x r))
    · simp
  let ev (u:SC):COp→L[ℂ]SC:=ContinuousLinearMap.apply ℂ SC u
  have he (v:SC):physicalSignKernel n k U x y v=∑' r:HIndex,f r v:=by
    exact (ev v).map_tsum hs
  have hf (r:HIndex):colorJ (f r u)=f r (colorJ u):=by
    unfold f
    split
    · simp only [ContinuousLinearMap.mul_apply,QColor_spinJ,physicalOrderTransport_spinJ n U hU]
    · simp only [ContinuousLinearMap.zero_apply]
      rw [←colorJReal_apply,map_zero]
  rw [he,he,←colorJReal_apply]
  change colorJReal (∑' r:HIndex,(ev u) (f r)) = _
  rw [colorJReal.map_tsum ((ev u).summable hs)]
  change (∑' r:HIndex,colorJReal (f r u)) = _
  simp_rw [colorJReal_apply,hf]

end
end XuGap.ActualNativePhysicalSignReality
#print axioms XuGap.ActualNativePhysicalSignReality.matrixGridPath_real
#print axioms XuGap.ActualNativePhysicalSignReality.matrixOrderTransport_real
#print axioms XuGap.ActualNativePhysicalSignReality.physicalOrderTransport_spinJ
#print axioms XuGap.ActualNativePhysicalSignReality.physicalSignKernel_spinJ
