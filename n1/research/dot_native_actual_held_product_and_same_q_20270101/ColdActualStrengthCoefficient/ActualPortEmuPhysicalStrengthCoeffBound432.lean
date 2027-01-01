import ActualPortMarkedStrength432
/-! Uniform physical field-strength coefficient bound on the literal
raw doubled SU2 plaquette, independent of the gauge field and period.
A coarse bound suffices for the finite weighted source coefficient mass. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix Finset
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 900000

theorem actualPortTargetPauliEntryNorm432(a:Fin 3)(i j:Fin 2):
    ‖actualPortTargetPauli432 a i j‖≤1:=by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [actualPortTargetPauli432,Complex.norm_I]

theorem actualPortTargetPauliTraceBound432(a:Fin 3)(g:TargetMatrixSU2):
    ‖Matrix.trace (actualPortTargetPauli432 a*g.val)‖≤4:=by
  have hg:g.val∈unitary (Op (Fin 2)):=(mem_specialUnitaryGroup_iff.mp g.property).1
  have hg' (i j:Fin 2):‖g.val i j‖≤1:=(norm_entry g.val i j).trans_eq (CStarRing.norm_of_mem_unitary hg)
  calc
    _≤∑ i:Fin 2,‖(actualPortTargetPauli432 a*g.val) i i‖:=norm_sum_le _ _
    _≤∑ _i:Fin 2,(2:ℝ):=by
      apply sum_le_sum
      intro i hi
      rw [Matrix.mul_apply]
      calc
        _≤∑ j:Fin 2,‖actualPortTargetPauli432 a i j*g.val j i‖:=norm_sum_le _ _
        _≤∑ _j:Fin 2,(1:ℝ):=by
          apply sum_le_sum
          intro j hj
          rw [norm_mul]
          exact (mul_le_mul (actualPortTargetPauliEntryNorm432 a i j) (hg' j i) (norm_nonneg _) (by norm_num:0≤(1:ℝ))).trans_eq (by ring)
        _=_:=by norm_num
    _=_:=by norm_num

theorem actualPortTargetStrengthCoeffNorm432 {N:Side}(U:TargetNativeGaugeField (N*2))(x:Site N)(rho sigma:Fin 4)(a:Fin 3):
    ‖actualPortTargetStrengthLight432 U x rho sigma a‖≤2:=by
  unfold actualPortTargetStrengthLight432
  rw [norm_div,norm_mul,Complex.norm_I,mul_one]
  norm_num
  exact (div_le_iff₀ (by norm_num:0<(2:ℝ))).2 (by
    norm_num
    exact actualPortTargetPauliTraceBound432 a _)
end
end Paper
#print axioms Paper.actualPortTargetPauliEntryNorm432
#print axioms Paper.actualPortTargetPauliTraceBound432
#print axioms Paper.actualPortTargetStrengthCoeffNorm432
