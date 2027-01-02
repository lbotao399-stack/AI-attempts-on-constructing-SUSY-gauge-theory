import Step05ActualNativeLaurentShiftWeighted432

/-! True actual original independent and dependent q contractions
on the same numbered Laurent tensor, weighted absolute summability
from literal integer shifts and finite axis sums. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem rawTopNativeLaurentWeightedFiniteSum432 {A:Type} {k:ℕ}(s:Finset A)
    (C:A→ActualStationaryLaurentExponent432 k→ℝ)(η:ℝ)
    (hC:∀j∈s,Summable (fun n=>rawTopNativeLaurentWeight432 η n*|C j n|)):
    Summable (fun n=>rawTopNativeLaurentWeight432 η n*|∑j∈s,C j n|):=by
  have hS:Summable (fun n=>∑j∈s,rawTopNativeLaurentWeight432 η n*|C j n|):=
    (hasSum_sum (fun j hj=>(hC j hj).hasSum)).summable
  apply Summable.of_nonneg_of_le (fun _=>mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) _ hS
  intro n
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le

theorem rawTopNativeLaurentWeightedSignedDifference432 {k:ℕ}
    (C D:ActualStationaryLaurentExponent432 k→ℝ)(η:ℝ)(s:ℝ)(hs:|s|=1)
    (hC:Summable (fun n=>rawTopNativeLaurentWeight432 η n*|C n|))
    (hD:Summable (fun n=>rawTopNativeLaurentWeight432 η n*|D n|)):
    Summable (fun n=>rawTopNativeLaurentWeight432 η n*|s*(C n-D n)|):=by
  apply Summable.of_nonneg_of_le (fun _=>mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) _ (hC.add hD)
  intro n
  rw [abs_mul,hs,one_mul]
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le).trans_eq (by unfold rawTopNativeLaurentWeight432; ring)

theorem rawTopNativeActualTensorExteriorContractWeighted432 {k:ℕ}(g:Fin k)(s:Fin (k+1))
    (C:ActualStationaryTensorExterior432 k)(η:ℝ)(hη:0≤η)
    (hC:rawTopNativeLaurentTensorWeighted432 C η):
    rawTopNativeLaurentTensorWeighted432 (actualTensorExteriorContractAt432 g s C) η:=by
  intro S
  unfold actualTensorExteriorContractAt432 actualPhysicalLaurentContract432
  apply rawTopNativeLaurentWeightedFiniteSum432
  intro j hj
  let t:ActualStationaryLaurentExponent432 k:=fun r=>if r=(g,j) then -1 else 0
  let W:=Function.update S s (insert j (S s))
  have he(n:ActualStationaryLaurentExponent432 k):
      Function.update n (g,j) (n (g,j)-1)=n+t:=by
    funext r
    by_cases hr:r=(g,j) <;>simp [hr,t]
    ring
  simp_rw [he]
  exact rawTopNativeLaurentWeightedSignedDifference432 (fun n=>C (n+t) W) (fun n=>C n W) η _ (by simp)
    (rawTopNativeLaurentShiftWeighted432 (fun n=>C n W) η hη (hC W) t) (hC W)

theorem rawTopNativeActualTensorDependentContractWeighted432 {k:ℕ}(active:Finset (Fin k))
    (C:ActualStationaryTensorExterior432 k)(η:ℝ)(hη:0≤η)
    (hC:rawTopNativeLaurentTensorWeighted432 C η):
    rawTopNativeLaurentTensorWeighted432 (actualTensorDependentContract432 active C) η:=by
  intro S
  unfold actualTensorDependentContract432
  dsimp only
  apply rawTopNativeLaurentWeightedFiniteSum432
  intro j hj
  let t:ActualStationaryLaurentExponent432 k:=fun r=>if r.1∈active∧r.2=j then 1 else 0
  let W:=Function.update S (Fin.last k) (insert j (S (Fin.last k)))
  have he(n:ActualStationaryLaurentExponent432 k):actualTensorDependentShift432 active n j=n+t:=rfl
  simp_rw [he]
  exact rawTopNativeLaurentWeightedSignedDifference432 (fun n=>C (n+t) W) (fun n=>C n W) η _ (by simp)
    (rawTopNativeLaurentShiftWeighted432 (fun n=>C n W) η hη (hC W) t) (hC W)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualTensorExteriorContractWeighted432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualTensorDependentContractWeighted432
