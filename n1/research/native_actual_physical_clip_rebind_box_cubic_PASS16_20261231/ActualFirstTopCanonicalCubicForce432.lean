import OriginalActualSixPhysicalRows851

/-! Actual Wilson startup (16.4) homogeneous cubic
-c_l k_1·k_rem,2; r²−|k|² and |k_rem|² start at degree4.
This reads its true fine color rows, after the complete original
canonical cubic matching, not per selected startup occurrence. -/
noncomputable section
namespace XuGap.ActualSixPhysicalRows851
open scoped BigOperators
variable {F A:Type*}[Fintype F]
abbrev ActualTopCurvatureRow (F:Type*) := F×Fin 3

def actualTopWilsonCubic432 (cℓ:ℝ)
    (k1 rem2:ActualTopCurvatureRow F→ℝ):ℝ:=
  -cℓ*(∑p,k1 p*rem2 p)

def actualTopWilsonCubicForce432 (cℓ:ℝ)
    (k1 rem2:ActualTopCurvatureRow F→ℝ)
    (Dk Drem:ActualTopCurvatureRow F→A→ℝ)(u:A):ℝ:=
  -cℓ*(∑p,(Dk p u*rem2 p+Drem p u*k1 p))

theorem actualTopWilsonCubicForce_coeff432 (cℓ:ℝ)
    (k1 rem2:ActualTopCurvatureRow F→ℝ)
    (Dk Drem:ActualTopCurvatureRow F→A→ℝ)(u:A)(s:ℝ):
    actualTopWilsonCubic432 cℓ (fun p=>k1 p+s*Dk p u)
      (fun p=>rem2 p+s*Drem p u)=
    actualTopWilsonCubic432 cℓ k1 rem2+
      s*actualTopWilsonCubicForce432 cℓ k1 rem2 Dk Drem u-
      cℓ*s^2*(∑p,Dk p u*Drem p u):=by
  have hsum :
      (∑p:ActualTopCurvatureRow F,(k1 p+s*Dk p u)*(rem2 p+s*Drem p u))=
      (∑p,k1 p*rem2 p)+s*(∑p,(Dk p u*rem2 p+Drem p u*k1 p))+
        s^2*(∑p,Dk p u*Drem p u):=by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  unfold actualTopWilsonCubic432 actualTopWilsonCubicForce432
  rw [hsum]
  ring

end XuGap.ActualSixPhysicalRows851
#print axioms XuGap.ActualSixPhysicalRows851.actualTopWilsonCubicForce_coeff432
