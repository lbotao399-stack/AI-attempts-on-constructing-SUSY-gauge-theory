import ActualPortAdjointLightPairing432
import ActualPortColorBasisOverlap432

/-! Actual native symmetric-square matter representation (with its
trivial Fin 1 factor removed) and exact literal Pauli matrix expression
under the same unitary change of color basis. -/
namespace Paper
open YM YM.CF Matrix
open scoped Matrix.Norms.L2Operator Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

def actualPortSymmetricSquareHom432 : YM.CF.SU.E →* UNI (Fin 3) where
  toFun u:=⟨YM.CF.SU.each (YM.CF.SU.fund u),YM.CF.SU.each_mem u⟩
  map_one' := Subtype.ext (by change YM.CF.SU.each (YM.CF.SU.fund 1)=1; rw [YM.CF.SU.fund_one,YM.CF.SU.each_one])
  map_mul' u v := Subtype.ext (by change YM.CF.SU.each (YM.CF.SU.fund (u*v))=YM.CF.SU.each (YM.CF.SU.fund u)*YM.CF.SU.each (YM.CF.SU.fund v); rw [YM.CF.SU.fund_mul,YM.CF.SU.each_mul])

def actualPortColorPauliUnitary432 : UNI (Fin 3) :=
  ⟨actualPortAdjointLightIntertwiner432,actualPortAdjointLightIntertwinerUnitary432⟩

def actualPortRealColorHom432 : YM.CF.SU.E →* UNI (Fin 3) where
  toFun u := ⟨twist actualPortColorPauliUnitary432 (actualPortSymmetricSquareHom432 u).val,
    Unitary.map_mem (twist actualPortColorPauliUnitary432) (actualPortSymmetricSquareHom432 u).property⟩
  map_one' := Subtype.ext (by change twist actualPortColorPauliUnitary432 (actualPortSymmetricSquareHom432 1).val=1; rw [map_one]; exact map_one _)
  map_mul' u v := Subtype.ext (by change twist actualPortColorPauliUnitary432 (actualPortSymmetricSquareHom432 (u*v)).val=twist actualPortColorPauliUnitary432 (actualPortSymmetricSquareHom432 u).val*twist actualPortColorPauliUnitary432 (actualPortSymmetricSquareHom432 v).val; rw [map_mul]; change twist actualPortColorPauliUnitary432 ((actualPortSymmetricSquareHom432 u).val*(actualPortSymmetricSquareHom432 v).val)=_; exact map_mul _ _ _)

theorem actualPortRealColorHomLiteral432 (u:YM.CF.SU.E):
    (actualPortRealColorHom432 u).val=actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 u) := by
  change twist actualPortColorPauliUnitary432 (YM.CF.SU.each (YM.CF.SU.fund u)) = _
  rw [twist_formula]
  change actualPortAdjointLightIntertwiner432*_*star actualPortAdjointLightIntertwiner432=_
  rw [← actualPortAdjointLightIntertwiner432_spec u,mul_assoc,actualPortAdjointLightIntertwinerUnitary432.2,mul_one]

def actualPortSlotEquiv432 : YM.CF.SU.Slot ≃ Fin 3 where
  toFun p:=p.2
  invFun a:=(0,a)
  left_inv p:=by rcases p with ⟨i,a⟩;fin_cases i;rfl
  right_inv a:=rfl

theorem actualPortActualMatterReindex432 (u:YM.CF.SU.E):
    Matrix.reindex actualPortSlotEquiv432 actualPortSlotEquiv432 (YM.CF.SU.matter u).val=
      (actualPortSymmetricSquareHom432 u).val := by
  ext i j
  simp [actualPortSlotEquiv432,actualPortSymmetricSquareHom432,YM.CF.SU.matter_matrix,YM.CF.SU.triple,Matrix.kronecker_apply]

end
end Paper
#print axioms Paper.actualPortRealColorHomLiteral432
#print axioms Paper.actualPortActualMatterReindex432
