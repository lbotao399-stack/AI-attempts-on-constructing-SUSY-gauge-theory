import XuGap.NativeFourierGradient947
import XuGap.NativeFourierInverse947
import XuGap.NativeOverlapSpinSymbol947
namespace XuGap.NativeFreeOverlapGradient947
noncomputable section
open scoped BigOperators InnerProductSpace
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947 XuGap.NativeFourierInverse947
open XuGap.NativeOverlapGradientSymbol947 XuGap.NativeOverlapSpinSymbol947 XuGap.MagneticSpin947
variable {N:ℕ} [NeZero N]

/-- Genuine finite periodic free chart overlap via the exact finite
Fourier inverse of its Wilson mass-one spin symbol. -/
def freeNativeOverlap (v:Site (N:=N)→Spin) : Site (N:=N)→Spin :=
  inverseTransform (fun k=>freeOverlap (momentum k) (transform v k))

theorem freeNativeOverlap_transform (v:Site (N:=N)→Spin) (k:Site (N:=N)) :
    transform (freeNativeOverlap v) k=freeOverlap (momentum k) (transform v k) :=
  transform_inverse _ _

/-- True original four-dimensional free native overlap gradient lower
bound, summed over the actual finite counting measure. It binds the
flat comparator used inside a local magnetic chart and has no
spectral assumption on the chosen vector. -/
theorem free_native_gradient_floor (v:Site (N:=N)→Spin) :
    (∑ i:Fin 4,∑ x:Site (N:=N),‖forwardDifference v i x‖^2)≤
      32*∑ x:Site (N:=N),‖freeNativeOverlap v x‖^2 := by
  have hN : 0<(N:ℝ)^4:=pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) _
  apply (mul_le_mul_left hN).mp
  rw [Finset.mul_sum]
  simp_rw [forward_energy_parseval]
  rw [Finset.sum_comm]
  have hL (k:Site (N:=N)) :
      (∑ i:Fin 4,2*wilsonZ (momentum k) i*‖transform v k‖^2)=
        2*wilsonT (momentum k)*‖transform v k‖^2:=by
    unfold wilsonT
    rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [hL]
  have hR := transform_parseval (freeNativeOverlap v)
  simp_rw [freeNativeOverlap_transform,freeOverlap_energy] at hR
  rw [←mul_assoc,mul_comm ((N:ℝ)^4) 32,mul_assoc,←hR,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (overlap_gradient_symbol_bound (momentum k)) (sq_nonneg _)

end
end XuGap.NativeFreeOverlapGradient947
#print axioms XuGap.NativeFreeOverlapGradient947.freeNativeOverlap_transform
#print axioms XuGap.NativeFreeOverlapGradient947.free_native_gradient_floor
