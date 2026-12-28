import BoxSteps

/-!
# Two winding characters and two diagonal phases of the exact translation array
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule Finset
variable {n r m : ℕ} [NeZero n]
open XuGap.NativeFourier947 (stdChar_norm stdChar_star)
open XuGap.MagneticSpin947 (Spin)
open AddChar
variable {t d : ℕ} [NeZero r] [NeZero t]
variable (h : n=m*r) (g : n=d*t)

def turnedSteps := orbitSteps (straight h) (reversed g)

omit [NeZero r] [NeZero t] in
theorem first_fourier (u : Layer n) :
    partialFourier (firstEdge (m:ZMod n) u) = turnedSteps h g 0 (partialFourier u) := by
  apply PiLp.ext
  rintro ⟨⟨x,k⟩,z,l⟩
  change partialValue _ x k z l = (1:ℂ) • partialValue u (x+1) (k - jump x m) z l
  rw [one_smul]
  simp only [partialValue,firstEdge_apply,phaseEdge,one_trans_smul,transform_twist]

omit [NeZero r] [NeZero t] in
theorem third_fourier (u : Layer n) :
    partialFourier (thirdEdge (-(d:ZMod n)) u) = (turnedSteps h g 2).symm (partialFourier u) := by
  apply PiLp.ext
  rintro ⟨⟨x,k⟩,z,l⟩
  change partialValue _ x k z l = (1:ℂ)⁻¹ • partialValue u x k (z+1) (l - jump z (-(d:ZMod n)))
  rw [inv_one,one_smul]
  simp only [partialValue,thirdEdge_apply,phaseEdge,transform_twist]

omit [NeZero t] in
theorem second_fourier (u : Layer n) :
    partialFourier (secondEdge r n u) = turnedSteps h g 1 (partialFourier u) := by
  apply PiLp.ext
  rintro ⟨⟨x,k⟩,z,l⟩
  change partialValue _ x k z l = turnPhase ((straight h).level (x,k)) • partialValue u x k z l
  simp only [straight_turn,partialValue,secondEdge_apply,one_trans_smul]
  rw [transform_shift (fun y => oneTransform (fun t => u ((x,y),(z,t))) l),smul_smul]

omit [NeZero r] in
theorem fourth_fourier (u : Layer n) :
    partialFourier (fourthEdge t n u) = turnedSteps h g 3 (partialFourier u) := by
  apply PiLp.ext
  rintro ⟨⟨x,k⟩,z,l⟩
  change partialValue _ x k z l = turnPhase ((reversed g).level (z,l)) • partialValue u x k z l
  have s (y : ZMod n) := transform_shift (fun j => u ((x,y),(z,j))) l
  simp only [reversed_turn,partialValue,fourthEdge_apply,one_trans_smul,s,smul_smul]

theorem forward_fourier (i : Fin 4) (u : Layer n) :
    partialFourier (boxSteps h g i u) = turnedSteps h g i (partialFourier u) := by
  fin_cases i
  · exact first_fourier h g u
  · exact second_fourier h g u
  · change partialFourier ((thirdEdge (-(d:ZMod n))).symm u) = turnedSteps h g 2 _
    apply (turnedSteps h g 2).symm.injective
    rw [←third_fourier,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.symm_apply_apply]
  · exact fourth_fourier h g u

theorem backward_fourier (i : Fin 4) (u : Layer n) :
    partialFourier ((boxSteps h g i).symm u) = (turnedSteps h g i).symm (partialFourier u) := by
  apply (turnedSteps h g i).injective
  rw [←forward_fourier,LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.first_fourier
#print axioms XuGap.MagneticGrid.third_fourier
#print axioms XuGap.MagneticGrid.second_fourier
#print axioms XuGap.MagneticGrid.fourth_fourier
#print axioms XuGap.MagneticGrid.forward_fourier
#print axioms XuGap.MagneticGrid.backward_fourier
