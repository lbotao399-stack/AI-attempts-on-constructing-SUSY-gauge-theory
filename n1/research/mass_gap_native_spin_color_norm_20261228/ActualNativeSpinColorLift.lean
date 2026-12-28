import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace XuGap.ActualNativeSpinColorLift
noncomputable section
open scoped BigOperators InnerProductSpace Matrix
variable {Spin:Type*} [NormedAddCommGroup Spin] [InnerProductSpace ℂ Spin] 

abbrev SpinColor (V:Type*):=PiLp 2 (fun _:Fin 3=>V)
local notation "SpinColors" => SpinColor Spin

def spinLiftLinear (A:Spin→L[ℂ]Spin):SpinColors→ₗ[ℂ]SpinColors where
  toFun u:= !₂[A (u 0),A (u 1),A (u 2)]
  map_add' u v:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  map_smul' a u:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp

theorem spinLiftLinear_bound (A:Spin→L[ℂ]Spin) (u:SpinColors):
    ‖spinLiftLinear A u‖≤‖A‖*‖u‖:=by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have ha:spinLiftLinear A u i=A (u i):=by fin_cases i <;> rfl
  rw [ha,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

def spinLift (A:Spin→L[ℂ]Spin):SpinColors→L[ℂ]SpinColors:=
  (spinLiftLinear A).mkContinuous ‖A‖ (spinLiftLinear_bound A)

theorem spinLift_apply (A:Spin→L[ℂ]Spin) (u:SpinColors) (i:Fin 3):
    spinLift A u i=A (u i):=by fin_cases i <;> rfl

theorem spinLift_norm (A:Spin→L[ℂ]Spin):‖spinLift A‖≤‖A‖:=
  (spinLiftLinear A).mkContinuous_norm_le (norm_nonneg _) (spinLiftLinear_bound A)

theorem spinLift_add (A B:Spin→L[ℂ]Spin):
    spinLift (A+B)=spinLift A+spinLift B:=by
  ext u i
  simp [spinLift_apply]

theorem spinLift_mul (A B:Spin→L[ℂ]Spin):
    spinLift (A*B)=spinLift A*spinLift B:=by
  ext u i
  simp [spinLift_apply,ContinuousLinearMap.mul_apply]

theorem spinLift_smul (c:ℂ) (A:Spin→L[ℂ]Spin):
    spinLift (c • A)=c • spinLift A:=by
  ext u i
  simp [spinLift_apply]

theorem spinLift_zero:spinLift (0:Spin→L[ℂ]Spin)=0:=by ext u i; simp [spinLift_apply]
theorem spinLift_one:spinLift (1:Spin→L[ℂ]Spin)=1:=by ext u i; simp [spinLift_apply]

variable [FiniteDimensional ℂ Spin]

/-- Exact actor on color components, not an arbitrary isometry on spin.
The physical ordered adjoint path is supplied through its matrix entries. -/
def colorLiftLinear (B:Matrix (Fin 3) (Fin 3) ℂ):SpinColors→ₗ[ℂ]SpinColors where
  toFun u:= !₂[∑ j:Fin 3,B 0 j • u j,∑ j:Fin 3,B 1 j • u j,∑ j:Fin 3,B 2 j • u j]
  map_add' u v:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [smul_add,Finset.sum_add_distrib]
  map_smul' a u:=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [Finset.smul_sum,smul_smul,mul_comm]

def colorLift (B:Matrix (Fin 3) (Fin 3) ℂ):SpinColors→L[ℂ]SpinColors:=
  (colorLiftLinear B).toContinuousLinearMap

theorem colorLift_apply (B:Matrix (Fin 3) (Fin 3) ℂ) (u:SpinColors) (i:Fin 3):
    colorLift B u i=∑ j:Fin 3,B i j • u j:=by fin_cases i <;> rfl

theorem spin_color_commute (A:Spin→L[ℂ]Spin) (B:Matrix (Fin 3) (Fin 3) ℂ):
    Commute (spinLift A) (colorLift B):=by
  change spinLift A*colorLift B=colorLift B*spinLift A
  ext u i
  simp only [ContinuousLinearMap.mul_apply,spinLift_apply,colorLift_apply,map_sum,map_smul]

theorem colorLift_add (A B:Matrix (Fin 3) (Fin 3) ℂ):
    (colorLift (A+B):SpinColors→L[ℂ]SpinColors)=colorLift A+colorLift B:=by
  ext u i
  simp [colorLift_apply,Matrix.add_apply,add_smul,Finset.sum_add_distrib]

theorem colorLift_neg (A:Matrix (Fin 3) (Fin 3) ℂ):
    (colorLift (-A):SpinColors→L[ℂ]SpinColors)=-(colorLift A):=by
  ext u i
  simp [colorLift_apply,Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib]

theorem colorLift_sub (A B:Matrix (Fin 3) (Fin 3) ℂ):
    (colorLift (A-B):SpinColors→L[ℂ]SpinColors)=colorLift A-colorLift B:=by
  rw [sub_eq_add_neg,sub_eq_add_neg,colorLift_add,colorLift_neg]

theorem colorLift_one:
    (colorLift (1:Matrix (Fin 3) (Fin 3) ℂ):SpinColors→L[ℂ]SpinColors)=1:=by
  ext u i
  simp [colorLift_apply,Matrix.one_apply,ite_smul,Finset.sum_ite_eq]

theorem colorLift_mul (A B:Matrix (Fin 3) (Fin 3) ℂ):
    (colorLift (A*B):SpinColors→L[ℂ]SpinColors)=colorLift A*colorLift B:=by
  ext u i
  simp only [colorLift_apply,ContinuousLinearMap.mul_apply,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

#print axioms XuGap.ActualNativeSpinColorLift.colorLift_add
#print axioms XuGap.ActualNativeSpinColorLift.colorLift_neg
#print axioms XuGap.ActualNativeSpinColorLift.colorLift_sub
#print axioms XuGap.ActualNativeSpinColorLift.colorLift_one
#print axioms XuGap.ActualNativeSpinColorLift.colorLift_mul
#print axioms XuGap.ActualNativeSpinColorLift.spinLiftLinear_bound
#print axioms XuGap.ActualNativeSpinColorLift.spinLift_apply
#print axioms XuGap.ActualNativeSpinColorLift.spinLift_norm
#print axioms XuGap.ActualNativeSpinColorLift.spinLift_add
#print axioms XuGap.ActualNativeSpinColorLift.spinLift_mul
#print axioms XuGap.ActualNativeSpinColorLift.spinLift_smul
#print axioms XuGap.ActualNativeSpinColorLift.spinLift_zero
#print axioms XuGap.ActualNativeSpinColorLift.spinLift_one
#print axioms XuGap.ActualNativeSpinColorLift.colorLift_apply
#print axioms XuGap.ActualNativeSpinColorLift.spin_color_commute
end
end XuGap.ActualNativeSpinColorLift
