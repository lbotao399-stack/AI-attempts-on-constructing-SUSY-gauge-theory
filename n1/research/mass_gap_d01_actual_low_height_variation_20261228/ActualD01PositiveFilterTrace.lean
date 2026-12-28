import XuGap.ActualD01SpectralProjection
import Mathlib.Tactic.Positivity
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace XuGap.ActualD01PositiveFilterTrace
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01
variable {n:ℕ} [NeZero n]
def positiveFilter (U:Config n) (q:ℝ):Op n:=
  spec (energyFrame U) (fun i=>q^2/(energyEigen U i+q^2))
theorem trace_spec_real (U:Config n) (v:Slot n→ℝ):
    (Matrix.trace (spec (energyFrame U) v)).re=∑ i,v i := by
  unfold spec
  rw [Matrix.trace_mul_comm,←mul_assoc,energyFrame_unitary_left,one_mul,Matrix.trace_diagonal]
  simp
theorem energy_eigen_nonzero (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (i:Slot n):energyEigen U i≠0 := by
  intro hz
  let w:Slot n→ℂ:=fun j=>energyFrame U j i
  have hw:inverseEnergy U *ᵥ w=0 := by
    rw [energy_spectral U]
    unfold spec
    have hw1:w=energyFrame U *ᵥ Pi.single i 1:=by funext j; simp [w,Matrix.mulVec,dotProduct,Pi.single_apply]
    rw [hw1]
    calc
      _=(energyFrame U * Matrix.diagonal (fun i=>(energyEigen U i:ℂ)) *
        (star (energyFrame U)*energyFrame U))*ᵥ Pi.single i 1:=by
          rw [Matrix.mulVec_mulVec]
          noncomm_ring
      _=energyFrame U*ᵥ ((Matrix.diagonal (fun i=>(energyEigen U i:ℂ)))*ᵥ Pi.single i 1):=by
          rw [energyFrame_unitary_left,mul_one,←Matrix.mulVec_mulVec]
      _=0:=by
        have hzero:(Matrix.diagonal (fun j:Slot n=>(energyEigen U j:ℂ)))*ᵥ Pi.single i 1=0 := by
          funext j
          rw [Matrix.mulVec_diagonal]
          change (energyEigen U j:ℂ)*(show Slot n→ℂ from Pi.single i 1) j=0
          by_cases hj:j=i <;> simp [hj,hz,Pi.single_apply]
        rw [hzero,Matrix.mulVec_zero]
  have hI:=actual_energy_inverse β U h hu
  have hI':(star ((overlap U)⁻¹)*(overlap U)⁻¹)*inverseEnergy U=1:=Matrix.mul_eq_one_comm.mp hI
  have hw0:w=0:=by
    calc
      w=(1:Op n)*ᵥ w:=by rw [Matrix.one_mulVec]
      _=(star ((overlap U)⁻¹)*(overlap U)⁻¹)*ᵥ (inverseEnergy U *ᵥ w):=by rw [Matrix.mulVec_mulVec,hI']
      _=0:=by rw [hw,Matrix.mulVec_zero]
  have hw1:star (energyFrame U)*ᵥ w=Pi.single i 1 := by
    have he:w=energyFrame U*ᵥ Pi.single i 1:=by funext j; simp [w,Matrix.mulVec,dotProduct,Pi.single_apply]
    rw [he,Matrix.mulVec_mulVec,energyFrame_unitary_left,Matrix.one_mulVec]
  rw [hw0,Matrix.mulVec_zero] at hw1
  have he:=congrFun hw1 i
  simp at he
theorem energy_eigen_positive (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (i:Slot n):0<energyEigen U i :=
  lt_of_le_of_ne (energy_eigen_nonnegative U i) (Ne.symm (energy_eigen_nonzero β U h hu i))
theorem actual_inverse_energy_spectral (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)):
    star (centeredInverse U)*centeredInverse U+1=spec (energyFrame U) (fun i=>(energyEigen U i)⁻¹) := by
  have hI:=actual_energy_inverse β U h hu
  rw [←actual_centered_positive_inverse_energy β U h hu] at hI
  have hJ:inverseEnergy U*spec (energyFrame U) (fun i=>(energyEigen U i)⁻¹)=1:=by
    rw [energy_spectral U,spec_mul _ (energyFrame_unitary_left U),←spec_one _ (energyFrame_unitary_right U)]
    apply congrArg (spec (energyFrame U))
    funext i
    simp [energy_eigen_nonzero β U h hu i]
  have hIl:=Matrix.mul_eq_one_comm.mp hI
  calc
    _=(star (centeredInverse U)*centeredInverse U+1)*1:=by rw [mul_one]
    _=(star (centeredInverse U)*centeredInverse U+1)*(inverseEnergy U*spec (energyFrame U) (fun i=>(energyEigen U i)⁻¹)):=by rw [hJ]
    _=_:=by rw [←mul_assoc,hIl,one_mul]
theorem actual_positive_filter_trace (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0)
    (hu:IsUnit (overlap U)) (q:ℝ) (hq:0<q) (p:ℕ) (hp:1≤p):
    (Matrix.trace ((positiveFilter U q)^p)).re≤q^2*(Matrix.trace (star (centeredInverse U)*centeredInverse U+1)).re := by
  rw [positiveFilter,spec_pow _ (energyFrame_unitary_left U) (energyFrame_unitary_right U),
    trace_spec_real,actual_inverse_energy_spectral β U h hu,trace_spec_real,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let e:=energyEigen U i
  have he:0<e:=energy_eigen_positive β U h hu i
  have hq2:0<q^2:=sq_pos_of_pos hq
  have hf:0≤q^2/(e+q^2):=div_nonneg hq2.le (add_nonneg he.le hq2.le)
  have hf1:q^2/(e+q^2)≤1:=(div_le_iff₀ (add_pos he hq2)).mpr (by linarith)
  change (q^2/(e+q^2))^p≤q^2*e⁻¹
  calc
    _≤q^2/(e+q^2):=by simpa only [pow_one] using pow_le_pow_of_le_one hf hf1 hp
    _≤q^2/e:=div_le_div_of_nonneg_left hq2.le he (by linarith)
    _=_:=div_eq_mul_inv _ _
#print axioms trace_spec_real
#print axioms energy_eigen_nonzero
#print axioms energy_eigen_positive
#print axioms actual_inverse_energy_spectral
#print axioms actual_positive_filter_trace
end
end XuGap.ActualD01PositiveFilterTrace
