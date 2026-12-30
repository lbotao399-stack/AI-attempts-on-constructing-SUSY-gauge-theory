import SourceGram

/-! Canonical Euclidean physical label reflection on the actual Paper.Field
carrier, with the target's C convention. This is the finite spin/field
algebra only; it does not assert reflection covariance of the literal
forward plaquette, the renormalizations or the source hierarchy. -/
open Matrix Complex
namespace Step18.Canonical
noncomputable section

def targetSpinReflection (axis : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Paper.chargeConj * Paper.gamma axis

def sourceCharge : Matrix (Fin 4) (Fin 4) ℂ :=
  -(Paper.realForm * Paper.gammaFive)

/-- The old donor C and the Target C differ by the exact sign in
the actual doubled-target Step05 convention. -/
theorem chargeConvention : sourceCharge = -Paper.chargeConj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceCharge, Paper.realForm, Paper.gammaFive, Paper.chargeConj]

theorem sourceSpinReflectionConvention (axis : Fin 4) :
    sourceCharge * Paper.gamma axis = -targetSpinReflection axis := by
  rw [chargeConvention, neg_mul, targetSpinReflection]

def targetSpinReflectionExplicit : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
 ![!![0,0,-I,0;0,0,0,I;-I,0,0,0;0,I,0,0], !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0],
   !![0,0,0,I;0,0,I,0;0,I,0,0;I,0,0,0], !![0,0,0,1;0,0,-1,0;0,-1,0,0;1,0,0,0]]
theorem targetSpinReflection_explicit (a : Fin 4) : targetSpinReflection a = targetSpinReflectionExplicit a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [targetSpinReflection,targetSpinReflectionExplicit,Paper.chargeConj,Paper.gamma,
      Matrix.mul_apply,Fin.sum_univ_four]
theorem targetSpinReflection_involutive (axis : Fin 4) :
    (targetSpinReflection axis).map star * targetSpinReflection axis = 1 := by
  rw [targetSpinReflection_explicit]
  fin_cases axis <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [targetSpinReflectionExplicit,Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I]

def chiralBilinearMatrix (upper : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  Paper.chargeConj * ((1/2 : ℂ) • (1 + (if upper then 1 else -1 : ℂ) • Paper.gammaFive))

def chiralBilinearMatrixExplicit (u : Bool) : Matrix (Fin 4) (Fin 4) ℂ := if u then
  !![0,1,0,0;-1,0,0,0;0,0,0,0;0,0,0,0]
  else !![0,0,0,0;0,0,0,0;0,0,0,-1;0,0,1,0]
theorem chiralBilinearMatrix_explicit (u : Bool) : chiralBilinearMatrix u = chiralBilinearMatrixExplicit u := by
  cases u <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chiralBilinearMatrix,chiralBilinearMatrixExplicit,Paper.chargeConj,Paper.gammaFive,
      Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four] <;> norm_num

set_option maxHeartbeats 2000000 in
/-- Antilinear reversal of a two-spinor bilinear changes its chirality.
The prefactor minus is the internal Koszul reversal of the two fields. -/
theorem targetBilinearReflection (axis : Fin 4) (upper : Bool) :
    -(targetSpinReflection axis)ᵀ * (chiralBilinearMatrix upper).map star *
      targetSpinReflection axis = chiralBilinearMatrix (!upper) := by
  rw [targetSpinReflection_explicit,chiralBilinearMatrix_explicit,chiralBilinearMatrix_explicit]
  cases upper <;> fin_cases axis <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [targetSpinReflectionExplicit,chiralBilinearMatrixExplicit,
      Matrix.mul_apply,Fin.sum_univ_four,Complex.I_mul_I]

def axisSign (axis i : Fin 4) : ℂ := if i = axis then -1 else 1

def targetReflectionCoeff (axis : Fin 4) : Paper.Field → Paper.Field → ℂ
  | .bilinear u, .bilinear v => if v = !u then 1 else 0
  | .strength ρ σ α, .strength ρ' σ' β =>
      if ρ = ρ' ∧ σ = σ' then axisSign axis ρ * axisSign axis σ *
        targetSpinReflection axis α β else 0
  | _, _ => 0

/-- On the actual canonical field basis: the odd clover-strength column has
its two tensor-index signs and the target spin matrix; the two chiral
bilinears are exchanged. No assertion that an arbitrary renormalization Z
commutes with this matrix is made. -/
def targetLabelReflection : LabelReflection where
  coeff := targetReflectionCoeff
  preserves_grade := by
    intro a l m h
    cases l <;> cases m <;> simp_all [targetReflectionCoeff, fieldOdd]

#print axioms chargeConvention
#print axioms sourceSpinReflectionConvention
#print axioms targetSpinReflection_explicit
#print axioms chiralBilinearMatrix_explicit
#print axioms targetSpinReflection_involutive
#print axioms targetBilinearReflection
#print axioms targetLabelReflection

end
end Step18.Canonical
