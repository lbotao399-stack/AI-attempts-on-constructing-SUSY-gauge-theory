import ActualOriginalCurrentEquationRows
import XuGap.WardCenteredLink

noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

/-- Each actual physical symmetry strike is a fixed pointwise
linear combination of the two true rotor derivatives. Native
centered_skew at m=0 supplies the required antisymmetry of C Ddot.
No derivative of held predecessor Ad coefficient is taken. -/
theorem originalSymmetricDiracStrike_skew
    (β:ℝ)(U:Config n)(x:Site n)(ν:Fin 4)(a:Fin 3)
    (hu:gaugeDensity β U≠0):
    (charge*originalSymmetricDiracStrike U x ν a : Op n)ᵀ=
      -(charge*originalSymmetricDiracStrike U x ν a : Op n):=by
  have he (e:Link n)(b:Fin 3):
      (charge*diracTangent (colorRotation e b) U : Op n)ᵀ=
        -(charge*diracTangent (colorRotation e b) U : Op n):=by
    simpa [massTangent] using centered_skew (colorRotation e b) β 0 U hu
  have hd:originalSymmetricDiracStrike U x ν a=
      (-1/2:ℂ) • (diracTangent (colorRotation (x,ν) a) U+
        ∑b:Fin 3,(adjColor (U (retreat x ν,ν))⁻¹ a b:ℂ) •
          diracTangent (colorRotation (retreat x ν,ν) b) U):=by
    ext i j
    simp [originalSymmetricDiracStrike_tangent,Matrix.sum_apply]
  rw [hd,mul_smul_comm,mul_add,Matrix.mul_sum,Matrix.transpose_smul,
    Matrix.transpose_add,Matrix.transpose_sum,he]
  simp_rw [mul_smul_comm,Matrix.transpose_smul,he,smul_neg]
  simp [Finset.sum_neg_distrib,smul_neg]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.originalSymmetricDiracStrike_skew
