import XuGap.ActualNativeSobolev
import XuGap.ActualNativeInverseSum
namespace XuGap.ActualNativeUniformSup
noncomputable section
open scoped BigOperators
open XuGap.NativeFourier947 XuGap.NativeFourierGradient947 XuGap.MagneticSpin947
open XuGap.ActualNativeSobolev XuGap.ActualNativeInverseSum
variable {N:ℕ} [NeZero N]

/-- Uniform genuine 4D lattice point-evaluation estimate: raw lattice
norm and raw forward gradient, not a false physical H¹ embedding. -/
theorem native_sup_raw (v:Site (N:=N)→Spin) (x:Site (N:=N)) :
    ‖v x‖^2≤2*((N:ℝ)^4)⁻¹*(∑ y:Site (N:=N),‖v y‖^2)+
      10*(∑ μ:Fin 4,∑ y:Site (N:=N),‖forwardDifference v μ y‖^2) := by
  have h:=sup_from_inverse_symbol v x 5 (by norm_num) (fun k hk=>freq_positive k hk) inverse_energy_sum
  nlinarith only [h]

#print axioms native_sup_raw
end
end XuGap.ActualNativeUniformSup
