import XuGap.NativeFourierGradient947
import XuGap.NativeFourierInverse947
import XuGap.NativeActualSmoothBand947
namespace XuGap.NativeSmoothBandGradient947
noncomputable section
open scoped BigOperators InnerProductSpace
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947 XuGap.NativeFourierInverse947
open XuGap.NativeActualSmoothBand947 XuGap.NativeSmoothBandSpin947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeOverlapGradientSymbol947 XuGap.MagneticSpin947
variable {N:ℕ} [NeZero N]

def centeredMomentum (k:Site (N:=N)) (i:Fin 4) : ℝ :=
  2*Real.pi*((k i).valMinAbs:ℝ)/(N:ℝ)

theorem centeredMomentum_bound (k:Site (N:=N)) (i:Fin 4) :
    |centeredMomentum k i|≤Real.pi := by
  have h:=ZMod.valMinAbs_mem_Ioc (k i)
  have h1 : -(N:ℝ)<((k i).valMinAbs:ℝ)*2:=by exact_mod_cast h.1
  have h2 : ((k i).valMinAbs:ℝ)*2≤(N:ℝ):=by exact_mod_cast h.2
  unfold centeredMomentum
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N) :0<(N:ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_left h1.le Real.pi_pos.le]
  · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N) :0<(N:ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]

theorem centeredCharacter (k:Site (N:=N)) (i:Fin 4) :
    ZMod.stdAddChar (k i)=Complex.exp (Complex.I*(centeredMomentum k i:ℂ)) := by
  have h:=ZMod.stdAddChar_coe (N:=N) (k i).valMinAbs
  rw [ZMod.coe_valMinAbs] at h
  rw [h]
  unfold centeredMomentum
  push_cast
  congr 1
  ring

theorem centered_forward_symbol (k:Site (N:=N)) (i:Fin 4) :
    ‖ZMod.stdAddChar (k i)-1‖^2=2*wilsonZ (centeredMomentum k) i := by
  rw [centeredCharacter,mul_comm Complex.I,Complex.exp_mul_I]
  unfold wilsonZ
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq (centeredMomentum k i)]

theorem centered_forward_parseval (v:Site (N:=N)→Spin) (i:Fin 4) :
    (N:ℝ)^4*∑ x:Site (N:=N),‖forwardDifference v i x‖^2=
      ∑ k:Site (N:=N),2*wilsonZ (centeredMomentum k) i*‖transform v k‖^2 := by
  rw [←transform_parseval]
  apply Finset.sum_congr rfl
  intro k hk
  rw [transform_difference,norm_smul,mul_pow,centered_forward_symbol]

def smoothFreeNative (m:ℕ) (v:Site (N:=N)→Spin) : Site (N:=N)→Spin :=
  inverseTransform (fun k=>smoothBandOperator m (centeredMomentum k) (transform v k))

/-- The actual smooth occupied free column at M=2m+1, on the entire
native finite lattice, has a gradient lower bound uniform in M and N.
This is the flat local input needed in original Band §2/§4; no
mass-one nearest-neighbor surrogate remains. -/
theorem smooth_free_native_gradient (m:ℕ) (v:Site (N:=N)→Spin) :
    (∑ i:Fin 4,∑ x:Site (N:=N),‖forwardDifference v i x‖^2)≤
      (16*Real.pi^2+16*(Real.pi^2/2+128*Real.pi^2*axisSum^4)^2)*
      ∑ x:Site (N:=N),‖smoothFreeNative m v x‖^2 := by
  let C:=16*Real.pi^2+16*(Real.pi^2/2+128*Real.pi^2*axisSum^4)^2
  have hN : 0<(N:ℝ)^4:=pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) _
  apply (mul_le_mul_left hN).mp
  rw [Finset.mul_sum]
  simp_rw [centered_forward_parseval]
  rw [Finset.sum_comm]
  have hL (k:Site (N:=N)) :
      (∑ i:Fin 4,2*wilsonZ (centeredMomentum k) i*‖transform v k‖^2)=
        2*wilsonT (centeredMomentum k)*‖transform v k‖^2:=by
    unfold wilsonT
    rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [hL]
  have hR := transform_parseval (smoothFreeNative m v)
  have hR' (k:Site (N:=N)) : transform (smoothFreeNative m v) k=
      smoothBandOperator m (centeredMomentum k) (transform v k):=transform_inverse _ _
  simp_rw [hR'] at hR
  change _≤(N:ℝ)^4*(C*∑ x,‖smoothFreeNative m v x‖^2)
  rw [←mul_assoc,mul_comm ((N:ℝ)^4) C,mul_assoc,←hR,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact smoothBandGradient_uniform m (centeredMomentum k) (centeredMomentum_bound k) (transform v k)

end
end XuGap.NativeSmoothBandGradient947
#print axioms XuGap.NativeSmoothBandGradient947.centeredMomentum_bound
#print axioms XuGap.NativeSmoothBandGradient947.centeredCharacter
#print axioms XuGap.NativeSmoothBandGradient947.centered_forward_symbol
#print axioms XuGap.NativeSmoothBandGradient947.centered_forward_parseval
#print axioms XuGap.NativeSmoothBandGradient947.smooth_free_native_gradient
