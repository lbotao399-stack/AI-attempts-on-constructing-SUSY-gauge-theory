import SpinRead

/-!
# The color trace in the regulator basis

The charged coordinates have unit weight. The neutral coordinate
has weight two. The three coefficients below use the actual real
i-Pauli frame, including its second-axis sign.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (colorBasis)

def colorRead (p q z : ℂ) : Fin 3 → ℂ :=
  ![(Real.sqrt 2:ℂ) * ((p+q)/2), (Real.sqrt 2:ℂ) * (Complex.I*(p-q)/2), (Real.sqrt 2:ℂ)*z]

theorem color_real (p q z : ℂ) (i : Fin 3) :
    colorRead (star q) (star p) (star z) i = star (colorRead p q z i) := by
  fin_cases i <;> simp [colorRead] <;> ring

theorem color_basis (p q z : ℂ) :
    (∑ i, colorRead p q z i • colorBasis i) =
      (Complex.I * (Real.sqrt 2:ℂ)) • !![z,p;q,-z] := by
  rw [Fin.sum_univ_three]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [colorRead,colorBasis] <;> ring_nf

theorem color_isometry (p q z u v w : ℂ) :
    (∑ i, star (colorRead p q z i) * colorRead u v w i) =
      star p * u + star q * v + 2 * (star z * w) := by
  have hs : (Real.sqrt 2:ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  simp [Fin.sum_univ_three,colorRead]
  ring_nf
  simp [hs, Complex.I_sq, map_ofNat]
  ring

theorem color_surjective (u : Fin 3 → ℂ) : ∃ p q z, colorRead p q z = u := by
  have hs : (Real.sqrt 2:ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  refine ⟨(Real.sqrt 2:ℂ) * (u 0 - Complex.I*u 1)/2,
    (Real.sqrt 2:ℂ) * (u 0 + Complex.I*u 1)/2, (Real.sqrt 2:ℂ)*u 2/2, ?_⟩
  funext i
  fin_cases i <;> simp [colorRead] <;> ring_nf <;> simp [hs, Complex.I_sq] <;> ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.color_real
#print axioms XuGap.MagneticGrid.color_basis
#print axioms XuGap.MagneticGrid.color_isometry
#print axioms XuGap.MagneticGrid.color_surjective
