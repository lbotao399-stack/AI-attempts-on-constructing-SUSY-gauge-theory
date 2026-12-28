import XuGap.ActualNativeSpinColorLift
namespace XuGap.ActualNativeColorNorm
noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open XuGap.ActualNativeSpinColorLift
abbrev Color:=EuclideanSpace ℂ (Fin 3)
abbrev Spin4:=EuclideanSpace ℂ (Fin 4)
abbrev SC:=SpinColor Spin4

def colorOp (B:Matrix (Fin 3) (Fin 3) ℂ):Color→L[ℂ]Color:=
  (Matrix.toEuclideanLin B).toContinuousLinearMap

theorem colorOp_apply (B:Matrix (Fin 3) (Fin 3) ℂ) (v:Color) (i:Fin 3):
    colorOp B v i=∑ j:Fin 3,B i j*v j:=by
  unfold colorOp
  change Matrix.toEuclideanLin B v i=_
  rw [Matrix.toEuclideanLin_apply]
  rfl

def spinColumn (u:SC) (s:Fin 4):Color:=(WithLp.equiv 2 (Fin 3→ℂ)).symm (fun i=>u i s)

theorem colorLift_column (B:Matrix (Fin 3) (Fin 3) ℂ) (u:SC) (s:Fin 4):
    spinColumn (colorLift B u) s=colorOp B (spinColumn u s):=by
  apply PiLp.ext
  intro i
  rw [colorOp_apply]
  change colorLift B u i s=_
  rw [colorLift_apply]
  change (EuclideanSpace.proj s) (∑ j:Fin 3,B i j • u j)=_
  rw [map_sum]
  simp only [map_smul]
  rfl

theorem spinColumn_norm_sum (u:SC):‖u‖^2=∑ s:Fin 4,‖spinColumn u s‖^2:=by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  change (∑ i:Fin 3,∑ s:Fin 4,‖u i s‖^2)=∑ s:Fin 4,∑ i:Fin 3,‖u i s‖^2
  exact Finset.sum_comm

/-- True color matrix operator norm bounds the lifted action on
all four spin components; no factor of lattice volume or color size. -/
theorem colorLift_norm (B:Matrix (Fin 3) (Fin 3) ℂ):
    ‖(colorLift B:SC→L[ℂ]SC)‖≤‖colorOp B‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  rw [spinColumn_norm_sum,mul_pow,spinColumn_norm_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [colorLift_column,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((colorOp B).le_opNorm _) 2

theorem colorLift_difference_norm (A B:Matrix (Fin 3) (Fin 3) ℂ):
    ‖(colorLift A:SC→L[ℂ]SC)-colorLift B‖≤‖colorOp (A-B)‖:=by
  rw [←colorLift_sub]
  exact colorLift_norm (A-B)

#print axioms XuGap.ActualNativeColorNorm.colorLift_difference_norm
#print axioms XuGap.ActualNativeColorNorm.colorOp_apply
#print axioms XuGap.ActualNativeColorNorm.colorLift_column
#print axioms XuGap.ActualNativeColorNorm.spinColumn_norm_sum
#print axioms XuGap.ActualNativeColorNorm.colorLift_norm
end
end XuGap.ActualNativeColorNorm
