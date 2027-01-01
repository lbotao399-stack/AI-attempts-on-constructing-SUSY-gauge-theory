import ActualOldNativeCurvatureAdjointCore432
import ActualOldNativeSameWindowResolventEntry432
/-! Genuine old SU(2) adjoint rotation at each physical retained
link. The block trace of the true three-color diagonal resolvent is
invariant under the physical local rotation, including shifted uI.
Physical Gram covariance and actual window reindex are separate
suppliers, not an assumed gauge of the interacting law. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
variable {E:Type}[Fintype E][DecidableEq E]
def actualOldNativePhysicalColorBlock432(g:E→SU2):Matrix (E×Fin 3) (E×Fin 3) ℝ:=
  fun i j=>if i.1=j.1 then actualOldNativeAdjointReal432 (g i.1) i.2 j.2 else 0
theorem actualOldNativePhysicalColorBlockLeft432(g:E→SU2):
    (actualOldNativePhysicalColorBlock432 g)ᵀ*actualOldNativePhysicalColorBlock432 g=1:=by
  ext ⟨i,c⟩ ⟨j,d⟩
  by_cases h:i=j
  · subst j
    have hh:=congrArg (fun A:Matrix (Fin 3) (Fin 3) ℝ=>A c d) (actualOldNativeAdjointRealLeft432 (g i))
    simpa [actualOldNativePhysicalColorBlock432,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
      ite_mul,mul_ite,Matrix.one_apply,Prod.mk.injEq,eq_comm] using hh
  · simp [actualOldNativePhysicalColorBlock432,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
      ite_mul,mul_ite,Matrix.one_apply,Prod.mk.injEq,eq_comm,h]
theorem actualOldNativePhysicalColorBlockRight432(g:E→SU2):
    actualOldNativePhysicalColorBlock432 g*(actualOldNativePhysicalColorBlock432 g)ᵀ=1:=by
  ext ⟨i,c⟩ ⟨j,d⟩
  by_cases h:i=j
  · subst j
    have hh:=congrArg (fun A:Matrix (Fin 3) (Fin 3) ℝ=>A c d) (actualOldNativeAdjointRealRight432 (g i))
    simpa [actualOldNativePhysicalColorBlock432,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
      ite_mul,mul_ite,Matrix.one_apply,Prod.mk.injEq,eq_comm] using hh
  · simp [actualOldNativePhysicalColorBlock432,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
      ite_mul,mul_ite,Matrix.one_apply,Prod.mk.injEq,eq_comm,h]
theorem actualOldNativePhysicalColorBlockTrace432(g:E→SU2)(A:Matrix (E×Fin 3) (E×Fin 3) ℝ)(e:E):
    ∑c:Fin 3,(actualOldNativePhysicalColorBlock432 g*A*(actualOldNativePhysicalColorBlock432 g)ᵀ) (e,c) (e,c)=
      ∑c:Fin 3,A (e,c) (e,c):=by
  have hp(c:Fin 3):
      (actualOldNativePhysicalColorBlock432 g*A*(actualOldNativePhysicalColorBlock432 g)ᵀ) (e,c) (e,c)=
        ∑d:Fin 3,∑k:Fin 3,actualOldNativeAdjointReal432 (g e) c k*A (e,k) (e,d)*actualOldNativeAdjointReal432 (g e) c d:=by
    simp [actualOldNativePhysicalColorBlock432,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
      Finset.sum_mul,ite_mul,mul_ite,eq_comm]
  simp_rw [hp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  have hh(k:Fin 3):∑c:Fin 3,actualOldNativeAdjointReal432 (g e) c k*A (e,k) (e,d)*
      actualOldNativeAdjointReal432 (g e) c d=
        (if k=d then 1 else 0)*A (e,k) (e,d):=by
    have hu:=congrArg (fun B:Matrix (Fin 3) (Fin 3) ℝ=>B k d) (actualOldNativeAdjointRealLeft432 (g e))
    have hu':∑c:Fin 3,actualOldNativeAdjointReal432 (g e) c k*actualOldNativeAdjointReal432 (g e) c d=
        if k=d then 1 else 0:=by simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using hu
    calc
      _=(∑c:Fin 3,actualOldNativeAdjointReal432 (g e) c k*actualOldNativeAdjointReal432 (g e) c d)*A (e,k) (e,d):=by
        rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro c _;ring
      _=_:=by rw [hu']
  simp_rw [hh,ite_mul,one_mul,zero_mul]
  simp

theorem actualOldNativePhysicalColorBlockShiftedInverse432(g:E→SU2)
    (A A':Matrix (E×Fin 3) (E×Fin 3) ℝ)
    (hA':A'=actualOldNativePhysicalColorBlock432 g*A*(actualOldNativePhysicalColorBlock432 g)ᵀ)
    (m u:ℝ)(hm:0<m)(hu:0≤u)
    (hA:(A-m•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ)).PosSemidef):
    (A'+u•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ))⁻¹=
      actualOldNativePhysicalColorBlock432 g*(A+u•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ))⁻¹*(actualOldNativePhysicalColorBlock432 g)ᵀ:=by
  let B:=actualOldNativePhysicalColorBlock432 g
  let C:=A+u•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ)
  have hBL:Bᵀ*B=1:=actualOldNativePhysicalColorBlockLeft432 g
  have hBR:B*Bᵀ=1:=actualOldNativePhysicalColorBlockRight432 g
  have hc: C.PosDef:=actualOldNativePositiveFloorPosDef432 C (m+u) (by linarith) (actualOldNativeShiftedFloor432 A m u hA)
  have hCi:C*C⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hc.isUnit)
  have hx:A'+u•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ)=B*C*Bᵀ:=by
    rw [hA']
    change B*A*Bᵀ+u•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ)=B*(A+u•1)*Bᵀ
    rw [mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,hBR]
  change _=B*C⁻¹*Bᵀ
  rw [hx]
  apply Matrix.inv_eq_right_inv
  rw [show (B*C*Bᵀ)*(B*C⁻¹*Bᵀ)=B*C*(Bᵀ*B)*C⁻¹*Bᵀ by noncomm_ring,
    hBL,mul_one,mul_assoc B C C⁻¹,hCi,mul_one,hBR]
theorem actualOldNativePhysicalColorBlockShiftedTrace432(g:E→SU2)
    (A A':Matrix (E×Fin 3) (E×Fin 3) ℝ)
    (hA':A'=actualOldNativePhysicalColorBlock432 g*A*(actualOldNativePhysicalColorBlock432 g)ᵀ)
    (m u:ℝ)(hm:0<m)(hu:0≤u)
    (hA:(A-m•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ)).PosSemidef)(e:E):
    ∑c:Fin 3,(A'+u•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ))⁻¹ (e,c) (e,c)=
      ∑c:Fin 3,(A+u•(1:Matrix (E×Fin 3) (E×Fin 3) ℝ))⁻¹ (e,c) (e,c):=by
  rw [actualOldNativePhysicalColorBlockShiftedInverse432 g A A' hA' m u hm hu hA]
  exact actualOldNativePhysicalColorBlockTrace432 g _ e
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalColorBlockLeft432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalColorBlockTrace432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalColorBlockShiftedTrace432
