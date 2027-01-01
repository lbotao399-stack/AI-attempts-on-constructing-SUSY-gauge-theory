import B7ActualOldAuthorColorTraceReconstruct432
import B7ActualOldAuthorPhysicalGroupEquiv432
import XuGap.ActualFiniteSU2OverlapU01

/-! Direct registration of the actual old real adjoint and the patched
author symmetric-square matrix. -/
noncomputable section
open Matrix Complex
open scoped Matrix BigOperators
namespace B7ActualOldAuthorColor
abbrev Old := XuGap.ActualFiniteSU2OverlapU01.SU2

def oldAdj (u : Old) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun a b => (XuGap.ActualFiniteSU2OverlapU01.adjColor u a b : ℂ)

theorem actual_old_basis : B = XuGap.ActualFiniteSU2OverlapU01.colorBasis := rfl
theorem actual_target_each (A : Matrix (Fin 2) (Fin 2) ℂ) :
    each A = YM.CF.SU.each A := rfl

theorem actual_old_coord (u : Old) (a b : Fin 3) :
    oldAdj u a b = coord
      (XuGap.ActualFiniteSU2OverlapU01.fundamental u * B b *
        star (XuGap.ActualFiniteSU2OverlapU01.fundamental u)) a := by
  let U := XuGap.ActualFiniteSU2OverlapU01.fundamental u
  have hanti : star (U*B b*star U)=-(U*B b*star U) := by
    rw [star_mul,star_star,star_mul,basis_anti]
    simp [mul_assoc]
  have hreal := coord_real _ hanti a
  rw [← Complex.conj_eq_iff_re.mp hreal]
  unfold oldAdj coord XuGap.ActualFiniteSU2OverlapU01.adjColor
    XuGap.ActualFiniteSU2OverlapU01.traceReal
  rw [←actual_old_basis]
  congr 1
  simp [Complex.mul_re,U,mul_assoc]

theorem actual_color_intertwiner (u : Old) :
    oldAdj u*C=C*YM.CF.SU.each
      (YM.CF.SU.fund (B7ActualOldAuthorPhysicalGroup.groupEquiv u)) := by
  let U := XuGap.ActualFiniteSU2OverlapU01.fundamental u
  have hdet : U.det=1 := u.property
  have hU : U*star U=1 := u.val.property.2
  have hJ : U.transpose*J=J*star U := by
    calc
      U.transpose*J = (U.transpose*J*U)*star U := by rw [mul_assoc _ U, hU,mul_one]
      _ = J*star U := by rw [J_invariant U hdet]
  ext a b
  have eqm : rt • ((U*sym b*U.transpose)*J) =
      U*(rt • (sym b*J))*star U := by
    rw [mul_assoc _ U.transpose, hJ]
    simp [mul_assoc,Matrix.mul_smul,Matrix.smul_mul]
  have hleft : rt • ((U*sym b*U.transpose)*J) =
      ∑ k : Fin 3, each U k b • (∑ j : Fin 3, C j k • B j) := by
    rw [←each_basis U b]
    rw [Matrix.sum_mul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.smul_mul,C_basis]
    simp [smul_smul,mul_comm]
  have hright : U*(rt • (sym b*J))*star U =
      ∑ k : Fin 3, C k b • (U*B k*star U) := by
    rw [←C_basis b]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [hleft,hright] at eqm
  have h := congrArg (fun X=>coord X a) eqm
  simp only [coord_sum,coord_smul,coord_basis, mul_ite,mul_one,mul_zero] at h
  have hc : ∀x:Fin 3,coord (U*B x*star U) a=oldAdj u a x :=
    fun x=>(actual_old_coord u a x).symm
  simp_rw [hc] at h
  rw [Matrix.mul_apply,Matrix.mul_apply,B7ActualOldAuthorPhysicalGroup.fundamental,
    ←actual_target_each]
  change (∑ x : Fin 3, oldAdj u a x*C x b)=∑ x : Fin 3, C a x*each U x b
  simpa [mul_comm] using h.symm
end B7ActualOldAuthorColor
