import XuGap.NativeFourierParseval947
import XuGap.NativeOverlapGradientSymbol947
namespace XuGap.NativeFourierGradient947
noncomputable section
open scoped BigOperators InnerProductSpace
open Finset XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeOverlapGradientSymbol947

variable {N:ℕ} [NeZero N] {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def coordinateStep (i:Fin 4) : Site (N:=N) := fun j=>if j=i then 1 else 0

def momentum (k:Site (N:=N)) (i:Fin 4) : ℝ := 2*Real.pi*(k i).val/(N:ℝ)

def forwardDifference (v:Site (N:=N)→E) (i:Fin 4) (x:Site (N:=N)) : E :=
  v (x+coordinateStep i)-v x

theorem character_coordinate (k:Site (N:=N)) (i:Fin 4) :
    character k (coordinateStep i)=ZMod.stdAddChar (k i) := by
  unfold character coordinateStep
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj hji
    simp [hji]
  · simp

theorem transform_translate (v:Site (N:=N)→E) (d:Site (N:=N)) (k:Site (N:=N)) :
    transform (fun x=>v (x+d)) k=character k d • transform v k := by
  unfold transform
  rw [Finset.smul_sum]
  let t : Site (N:=N) ≃ Site (N:=N) := Equiv.addRight d
  apply Fintype.sum_equiv t
  intro x
  change star (character k x) • v (x+d)=character k d • (star (character k (x+d)) • v (x+d))
  rw [←character_mul,star_mul,smul_smul]
  have h : character k d*star (character k d)=1 := by
    change character k d*starRingEnd ℂ (character k d)=1
    rw [Complex.mul_conj',character_norm]
    norm_num
  rw [←mul_assoc,h,one_mul]

theorem transform_difference (v:Site (N:=N)→E) (i:Fin 4) (k:Site (N:=N)) :
    transform (forwardDifference v i) k=(ZMod.stdAddChar (k i)-1) • transform v k := by
  unfold forwardDifference
  have h : transform (fun x=>v (x+coordinateStep i)-v x) k=
      transform (fun x=>v (x+coordinateStep i)) k-transform v k := by
    unfold transform
    simp_rw [smul_sub,Finset.sum_sub_distrib]
  rw [h,transform_translate,character_coordinate,sub_smul,one_smul]

theorem character_momentum (k:Site (N:=N)) (i:Fin 4) :
    ZMod.stdAddChar (k i)=Complex.exp (Complex.I*(momentum k i:ℂ)) := by
  have h := ZMod.stdAddChar_coe (N:=N) ((k i).val:ℤ)
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at h
  rw [h]
  unfold momentum
  push_cast
  congr 1
  ring

theorem forward_symbol_energy (k:Site (N:=N)) (i:Fin 4) :
    ‖ZMod.stdAddChar (k i)-1‖^2=2*wilsonZ (momentum k) i := by
  rw [character_momentum,mul_comm Complex.I,Complex.exp_mul_I]
  unfold wilsonZ
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  nlinarith [Real.sin_sq_add_cos_sq (momentum k i)]

theorem forward_energy_parseval (v:Site (N:=N)→E) (i:Fin 4) :
    (N:ℝ)^4*∑ x:Site (N:=N),‖forwardDifference v i x‖^2=
      ∑ k:Site (N:=N),2*wilsonZ (momentum k) i*‖transform v k‖^2 := by
  rw [←transform_parseval]
  apply Finset.sum_congr rfl
  intro k hk
  rw [transform_difference,norm_smul,mul_pow,forward_symbol_energy]

end
end XuGap.NativeFourierGradient947
#print axioms XuGap.NativeFourierGradient947.character_coordinate
#print axioms XuGap.NativeFourierGradient947.transform_translate
#print axioms XuGap.NativeFourierGradient947.transform_difference
#print axioms XuGap.NativeFourierGradient947.character_momentum
#print axioms XuGap.NativeFourierGradient947.forward_symbol_energy
#print axioms XuGap.NativeFourierGradient947.forward_energy_parseval
