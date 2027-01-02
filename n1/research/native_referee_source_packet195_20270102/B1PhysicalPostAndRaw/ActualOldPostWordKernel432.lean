import OriginalActualWickAllOutputBound851
import Mathlib.Data.Finset.Sort
namespace XuGap.ActualExteriorCoefficientRead851
open ActualWickOrderedRecords851 ActualWickGeneratedBase851
noncomputable section
variable {Out:Type}[LinearOrder Out][Fintype Out]
local notation "Ext"=>ExteriorAlgebra ℂ (Out→₀ℂ)
omit [Fintype Out] in
theorem actualOpenProductAppend432 (w v:List Out):
    openProduct (signedBasis Out) (w++v)=
      openProduct (signedBasis Out) w*openProduct (signedBasis Out) v:=by
  induction w with
  | nil=>simp [openProduct]
  | cons a w ih=>simp [openProduct,ih,mul_assoc]
def actualPostWordKernel432(w:List Out)(out src:Finset Out):ℂ:=
  actualOutputCoefficient out (openProduct (signedBasis Out) w*actualOutputBasis src)
theorem actualPostWordKernelColumn432(w:List Out)(src:Finset Out):
    (∑out:Finset Out,‖actualPostWordKernel432 w out src‖)≤1:=by
  classical
  have h:actualOutputBasis (O:=Out) src=openProduct (signedBasis Out) (src.sort (·≤·)):=by
    simpa only [Finset.sort_toFinset] using actualSortedOpenBasis (src.sort (·≤·)) src.sortedLT_sort.pairwise
  simp_rw [actualPostWordKernel432,h,←actualOpenProductAppend432]
  exact actualCanonicalAllTargets _
theorem actualPostWordKernelExact432(w:List Out)(v:Ext)(out:Finset Out):
    actualOutputCoefficient out (openProduct (signedBasis Out) w*v)=
      ∑src:Finset Out,actualPostWordKernel432 w out src*actualOutputCoefficient src v:=by
  classical
  conv_lhs =>
    rw [←(actualOutputBasis (O:=Out)).sum_repr v]
  simp only [Finset.mul_sum,map_sum,mul_smul_comm,map_smul,smul_eq_mul,
    actualPostWordKernel432,actualOutputCoefficient]
  apply Finset.sum_congr rfl
  intro src _
  rw [mul_comm]
  rfl
theorem actualPostWordKernelAllTargets432(w:List Out)(v:Finset Out→ℂ):
    (∑out:Finset Out,‖∑src:Finset Out,actualPostWordKernel432 w out src*v src‖)≤
      ∑src:Finset Out,‖v src‖:=by
  classical
  calc
    _≤∑out:Finset Out,∑src:Finset Out,‖actualPostWordKernel432 w out src*v src‖:=
      Finset.sum_le_sum (fun _ _=>norm_sum_le _ _)
    _=∑src:Finset Out,(∑out:Finset Out,‖actualPostWordKernel432 w out src‖)*‖v src‖:=by
      rw [Finset.sum_comm]
      simp only [norm_mul,Finset.sum_mul]
    _≤_:=Finset.sum_le_sum (fun src _=>
      (mul_le_mul_of_nonneg_right (actualPostWordKernelColumn432 w src) (norm_nonneg _)).trans_eq (one_mul _))
end
end XuGap.ActualExteriorCoefficientRead851
#print axioms XuGap.ActualExteriorCoefficientRead851.actualPostWordKernelColumn432
#print axioms XuGap.ActualExteriorCoefficientRead851.actualPostWordKernelExact432
#print axioms XuGap.ActualExteriorCoefficientRead851.actualPostWordKernelAllTargets432
