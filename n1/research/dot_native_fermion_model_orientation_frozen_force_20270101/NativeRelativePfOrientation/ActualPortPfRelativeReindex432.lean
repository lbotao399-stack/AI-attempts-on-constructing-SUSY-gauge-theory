import YM.CF.Sedge.Pause
import ActualPortRawFirstBerezin432

/-! Relative top Pfaffian and Berezin identities are independent of
the enumeration orientation. Transfer the undivided equality by
the exact original Fock relabel map, never dividing by Pfaffians. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 800000
variable {n m:Type*}[Fintype n][Fintype m][LinearOrder n][LinearOrder m]

theorem actualPortFilledTop432 (A:Op n):
    filled (1:Op n) A=pf A univ • basisKet univ := by
  have hu:cutM (univ:Finset n)=1:=by ext i j;simp [cutM,Matrix.diagonal_apply,Matrix.one_apply]
  rw [←hu,filled,cutLine,cut_oneAct]
  rfl

theorem actualPortPfRelativeReindex432 (e:n≃m)(A C:Op n)(z:ℂ)
    (ha:Aᵀ= -A)(hc:Cᵀ= -C)(h:pf A univ=pf C univ*z):
    pf (portW e A) univ=pf (portW e C) univ*z := by
  have hfill:filled (1:Op n) A=z • filled (1:Op n) C:=by
    rw [actualPortFilledTop432,actualPortFilledTop432,h,smul_smul,mul_comm z]
  have he:portW e (1:Op n)=1:=by
    ext i j
    simp [portW,Matrix.submatrix_apply,Matrix.one_apply]
  have hu:cutM (univ:Finset n)=1:=by ext i j;simp [cutM,Matrix.diagonal_apply,Matrix.one_apply]
  have hp:IsStarProjection (1:Op n):=by rw [←hu];exact cutM_idp univ
  have hr:filled (1:Op m) (portW e A)=z • filled (1:Op m) (portW e C):=by
    rw [←he,relabelF e ha hp,relabelF e hc hp,←carts_s e,←hfill]
  rw [actualPortFilledTop432,actualPortFilledTop432] at hr
  have ht:=congrArg (fun v:Wave m=>v.ofLp univ) hr
  simpa [Pi.smul_apply,smul_eq_mul,mul_comm] using ht

theorem actualPortBerezinRelativeReindex432 (e:n≃m)(A C:Op n)(z:ℂ)
    (ha:Aᵀ= -A)(hc:Cᵀ= -C)(h:pf A univ=pf C univ*z):
    actualPortBerezinLight432 (actualPortGrassGaussian432 (portW e A))=
      actualPortBerezinLight432 (actualPortGrassGaussian432 (portW e C))*z :=
  actualPortBerezinPfRelative432 _ _ z (actualPortPfRelativeReindex432 e A C z ha hc h)

end
end Paper
#print axioms Paper.actualPortFilledTop432
#print axioms Paper.actualPortPfRelativeReindex432
#print axioms Paper.actualPortBerezinRelativeReindex432
