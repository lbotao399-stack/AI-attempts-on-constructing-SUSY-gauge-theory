import B7ActualOldOriginalWholeObsGauge432
import LatticeGap.Xi.Nodes

/-! Actual plusRaw color contraction, preserved by a true site-color
rotation in the original Obs free algebra, before any Berezin quotient. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open B7ActualOldPhysicalColorGauge
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def colorRow (x:Site n)(α:Fin 4)(u:SU2)(a:Fin 3):Obs n :=
  ∑b:Fin 3,adMatrix u a b • FreeAlgebra.ι ℂ (x,α,b)

theorem actual_colorBilinear_invariant (x:Site n)(α β:Fin 4)(u:SU2):
    (∑a:Fin 3,colorRow x α u a*colorRow x β u a)=
      ∑b:Fin 3,(FreeAlgebra.ι ℂ (x,α,b):Obs n)*FreeAlgebra.ι ℂ (x,β,b):=by
  classical
  simp only [colorRow,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext c
    rw [Finset.sum_comm]
  -- the coefficient of each original ordered color pair is (Ad^T Ad)_{bc}.
  simp_rw [←Finset.sum_smul]
  have h (b c:Fin 3): (∑ a:Fin 3,adMatrix u a b*adMatrix u a c)=
      if b=c then 1 else 0:=by
    have hh:=congrFun (congrFun (ad_transpose_mul u) b) c
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using hh
  simp_rw [h]
  simp [ite_smul]

theorem obsGauge_ι (g:Site n→SU2)(x:Site n)(α:Fin 4)(a:Fin 3):
    obsGauge g (FreeAlgebra.ι ℂ (x,α,a))=colorRow x α (g x) a:=by
  classical
  simp only [obsGauge,FreeAlgebra.lift_ι_apply,LatticeGap.row,groupMatrix_apply]
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ y:Site n,if x=y then colorRow x α (g x) a else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h:x=y
      · subst y
        rw [if_pos rfl,Fintype.sum_prod_type]
        simp [colorRow,ite_smul]
      · simp [h]
    _ = _ := by simp

theorem actual_colorBilinear_obsGauge (g:Site n→SU2)(x:Site n)(α β:Fin 4):
    obsGauge g (∑a:Fin 3,(FreeAlgebra.ι ℂ (x,α,a):Obs n)*FreeAlgebra.ι ℂ (x,β,a))=
      ∑a:Fin 3,(FreeAlgebra.ι ℂ (x,α,a):Obs n)*FreeAlgebra.ι ℂ (x,β,a):=by
  simp only [map_sum,map_mul,obsGauge_ι]
  exact actual_colorBilinear_invariant x α β (g x)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_colorBilinear_obsGauge
