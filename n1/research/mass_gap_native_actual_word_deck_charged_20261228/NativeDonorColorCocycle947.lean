import XuGap.NativeDonorColorReality947
import XuGap.NativePTransitionCocycle947
namespace XuGap.NativeDonorColorCocycle947
noncomputable section
open scoped Matrix
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativeDonorColorBridge947 XuGap.NativeDonorColorReality947
open XuGap.ActualNativeColorNorm

abbrev COp:=Color→L[ℂ]Color

theorem donorAd_one:donorAd (1:U)=1:=by
  apply ContinuousLinearMap.ext
  intro w
  apply donorColorMatrix_injective
  rw [donorAd_matrix]
  simp

theorem donorAd_centralMinus:donorAd centralMinus=1:=by
  apply ContinuousLinearMap.ext
  intro w
  apply donorColorMatrix_injective
  rw [donorAd_matrix]
  change (-1:Mat)*donorColorMatrix w*(-1)=donorColorMatrix w
  simp

def donorAdUnits (u:U):COpˣ where
  val:=donorAd u
  inv:=donorAd u⁻¹
  val_inv:=by rw [←donorAd_mul,mul_inv_cancel,donorAd_one]
  inv_val:=by rw [←donorAd_mul,inv_mul_cancel,donorAd_one]

def donorAdHom:U→*COpˣ where
  toFun:=donorAdUnits
  map_one':=Units.ext donorAd_one
  map_mul' u v:=Units.ext (donorAd_mul u v)

theorem donorAd_central_pow (n:ℤ):donorAd (centralMinus^n)=1:=by
  have hc:donorAdHom centralMinus=1:=Units.ext donorAd_centralMinus
  have h:donorAdHom (centralMinus^n)=1:=by rw [map_zpow,hc,one_zpow]
  exact congrArg (fun u:COpˣ=>(u:COp)) h

theorem donorAd_gamma_add (k l:Shift):donorAd (gamma k)*donorAd (gamma l)=donorAd (gamma (k+l)):=by
  rw [←donorAd_mul,gamma_cocycle,donorAd_mul,donorAd_central_pow,one_mul]

theorem donorAd_gamma_reverse (k:Shift):donorAd (gamma k)*donorAd (gamma (-k))=1:=by
  rw [donorAd_gamma_add,add_neg_cancel]
  have h:gamma (0:Shift)=1:=by simp [gamma]
  rw [h,donorAd_one]

end
end XuGap.NativeDonorColorCocycle947
#print axioms XuGap.NativeDonorColorCocycle947.donorAd_one
#print axioms XuGap.NativeDonorColorCocycle947.donorAd_centralMinus
#print axioms XuGap.NativeDonorColorCocycle947.donorAd_central_pow
#print axioms XuGap.NativeDonorColorCocycle947.donorAd_gamma_add
#print axioms XuGap.NativeDonorColorCocycle947.donorAd_gamma_reverse
