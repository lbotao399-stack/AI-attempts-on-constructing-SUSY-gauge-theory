import ActualOldNativeSameWindowResolventSecond432
/-! Exact grouped-color cancellation at one physical link. The
flat matrix must be genuinely scalar in color and a linear
perturbation must be blockwise traceless, not merely traceless
globally. No physical derivative premise is silently inferred. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators
variable {E:Type}[Fintype E][DecidableEq E]
def actualOldNativeScalarColorLift432 (B:Matrix E E ℝ):
    Matrix (E×Fin 3) (E×Fin 3) ℝ :=
  fun i j=>if i.2=j.2 then B i.1 j.1 else 0
theorem actualOldNativeScalarColorLiftMul432(B C:Matrix E E ℝ):
    actualOldNativeScalarColorLift432 B*actualOldNativeScalarColorLift432 C=
      actualOldNativeScalarColorLift432 (B*C):=by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hab:a=b
  · subst b
    simp [Matrix.mul_apply,Fintype.sum_prod_type,actualOldNativeScalarColorLift432,eq_comm]
  · simp [Matrix.mul_apply,Fintype.sum_prod_type,actualOldNativeScalarColorLift432,eq_comm,hab]
theorem actualOldNativeScalarColorLiftOne432:
    actualOldNativeScalarColorLift432 (1:Matrix E E ℝ)=1:=by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hab:a=b <;> by_cases hij:i=j <;>
    simp [actualOldNativeScalarColorLift432,Matrix.one_apply,Prod.mk.injEq,hab,hij]
theorem actualOldNativeScalarColorLiftInv432(B:Matrix E E ℝ)
    (hB:IsUnit B):
    (actualOldNativeScalarColorLift432 B)⁻¹=
      actualOldNativeScalarColorLift432 B⁻¹:=by
  have hb:=Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have h1:actualOldNativeScalarColorLift432 B*actualOldNativeScalarColorLift432 B⁻¹=1:=by
    rw [actualOldNativeScalarColorLiftMul432,hb,actualOldNativeScalarColorLiftOne432]
  exact Matrix.inv_eq_right_inv h1
theorem actualOldNativeGroupedColorLinearCancel432
    (B:Matrix E E ℝ)(F:Matrix (E×Fin 3) (E×Fin 3) ℝ)
    (hF:∀i j:E,∑c:Fin 3,F (i,c) (j,c)=0)(e:E):
    ∑c:Fin 3,(actualOldNativeScalarColorLift432 B*F*
      actualOldNativeScalarColorLift432 B) (e,c) (e,c)=0:=by
  have hPoint (c:Fin 3):
      (actualOldNativeScalarColorLift432 B*F*
        actualOldNativeScalarColorLift432 B) (e,c) (e,c)=
      ∑j:E,∑i:E,B e i*F (i,c) (j,c)*B j e:=by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,actualOldNativeScalarColorLift432,
      Finset.sum_mul,eq_comm]
  simp_rw [hPoint]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [←Finset.sum_mul,←Finset.mul_sum,hF,mul_zero,zero_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScalarColorLiftMul432
#print axioms Step17Source.Occupied.Marked.actualOldNativeScalarColorLiftOne432
#print axioms Step17Source.Occupied.Marked.actualOldNativeScalarColorLiftInv432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGroupedColorLinearCancel432
