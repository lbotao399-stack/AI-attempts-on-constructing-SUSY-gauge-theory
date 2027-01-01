import ActualOldReverseSelectedScalarPhysicalMove432

/-! Critical scope: a physical signed coordinate change can
rotate the three active colors. Individual selected affine
square exponentials must NOT be regarded as scalar-invariant.
Group each true complete ordered color block, with the
original selected mask/owner identical across its colors,
before using orthogonal covariance. No new multiplier or
selected label. Native source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open Matrix
open scoped Matrix BigOperators
noncomputable section

theorem actualOldPhysicalOrthogonalColorSquare432
    (O:Matrix (Fin 3) (Fin 3) ℝ)(hO:O.transpose*O=1)(x:Fin 3→ℝ):
    (∑i:Fin 3,((O*ᵥx) i)^2)=∑i:Fin 3,(x i)^2:=by
  change dotProduct (O*ᵥx) (O*ᵥx)=dotProduct x x
  rw [←Matrix.dotProduct_mulVec,←Matrix.mulVec_mulVec,hO,Matrix.one_mulVec]

theorem actualOldPhysicalComplexExpColorBlock432
    (O:Matrix (Fin 3) (Fin 3) ℝ)(hO:O.transpose*O=1)
    (x:Fin 3→ℝ)(κ:ℂ):
    (∏i:Fin 3,Complex.exp (κ*((O*ᵥx) i:ℂ)^2))=
      ∏i:Fin 3,Complex.exp (κ*(x i:ℂ)^2):=by
  rw [←Complex.exp_sum,←Complex.exp_sum,←Finset.mul_sum,←Finset.mul_sum]
  congr 2
  exact_mod_cast actualOldPhysicalOrthogonalColorSquare432 O hO x

/-- Exact anti-linear partner (β and every appropriate
complex coefficient conjugated). The vector O and all
original physical affine coordinates are real. -/
theorem actualOldPhysicalComplexExpColorBlockConj432
    (O:Matrix (Fin 3) (Fin 3) ℝ)(hO:O.transpose*O=1)
    (x:Fin 3→ℝ)(κ:ℂ):
    (∏i:Fin 3,Complex.exp (star κ*((O*ᵥx) i:ℂ)^2))=
      star(∏i:Fin 3,Complex.exp (κ*(x i:ℂ)^2)):=by
  rw [actualOldPhysicalComplexExpColorBlock432 O hO]
  simp only [map_prod,←Complex.exp_conj,map_mul,map_pow,Complex.conj_ofReal]

/-- For literal selected current or mean affine generators,
the physical block must be identified as all three original
numbered occurrences in the actual owner. The exact original
energy formula provides h/h'; no individual color covariance
hypothesis, no altered scalar value. -/
theorem actualOldPhysicalMandatorySelectedColorBlock432
    (O:Matrix (Fin 3) (Fin 3) ℝ)(hO:O.transpose*O=1)
    (x:Fin 3→ℝ)(κ:ℂ)(F F':Fin 3→ℂ)
    (h:∀i,F i=Complex.exp (κ*(x i:ℂ)^2))
    (h':∀i,F' i=Complex.exp (κ*((O*ᵥx) i:ℂ)^2)):
    (∏i:Fin 3,F' i)=∏i:Fin 3,F i:=by
  simp_rw [h,h']
  exact actualOldPhysicalComplexExpColorBlock432 O hO x κ

theorem actualOldPhysicalMandatorySelectedColorBlockAnti432
    (O:Matrix (Fin 3) (Fin 3) ℝ)(hO:O.transpose*O=1)
    (x:Fin 3→ℝ)(κ:ℂ)(F F':Fin 3→ℂ)
    (h:∀i,F i=Complex.exp (κ*(x i:ℂ)^2))
    (h':∀i,F' i=Complex.exp (star κ*((O*ᵥx) i:ℂ)^2)):
    (∏i:Fin 3,F' i)=star(∏i:Fin 3,F i):=by
  simp_rw [h,h']
  exact actualOldPhysicalComplexExpColorBlockConj432 O hO x κ

end
end XuGap.ActualGeneratedComponentIntegrated851
