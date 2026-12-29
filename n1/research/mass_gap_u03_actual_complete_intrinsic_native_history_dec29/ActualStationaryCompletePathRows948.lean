import XuGap.ActualStationaryCompletePathBudget948
import XuGap.ActualStationaryCompleteRadius948

/-! Full countable generated H_k product row/column budgets; finite
endpoints and distinct countable original labels never merged. -/
noncomputable section
namespace XuGap.ActualStationaryCompletePathRows948
open scoped BigOperators
open XuGap.NativeStationaryMarkedGeometry947 XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryCompletePathBudget948 XuGap.ActualStationaryCompleteRadius948
variable {X M L R:Type*} [Fintype X]

theorem complete_product_rows (d:X→X→ℝ) (ρ:X→M→ℝ) (hd:∀ x y,0≤d x y)
    (hρ0:∀ x m,0≤ρ x m) (hρ:∀ x y m,ρ x m≤d x y+ρ y m)
    (ht:∀ x y z,d x z≤d x y+d y z) (a:ℝ) (ha:0≤a)
    (A:X→X→L→ℂ) (B:X→X→R→ℂ) (e:X→X→L→List M) (f:X→X→R→List M)
    (hF:∀ y z r,(f y z r).length≤2)
    (hA:∀ x y,Summable (fun l=>rootedWeight (3*a) (completeRadius d ρ x y (e x y l))*‖A x y l‖))
    (hB:∀ y z,Summable (fun r=>rootedWeight a (completeRadius d ρ y z (f y z r))*‖B y z r‖))
    (MA MB:ℝ) (hMA:0≤MA) (hMB:0≤MB)
    (hAr:∀ x,∑ y,∑' l,rootedWeight (3*a) (completeRadius d ρ x y (e x y l))*‖A x y l‖≤MA)
    (hAc:∀ y,∑ x,∑' l,rootedWeight (3*a) (completeRadius d ρ x y (e x y l))*‖A x y l‖≤MA)
    (hBr:∀ y,∑ z,∑' r,rootedWeight a (completeRadius d ρ y z (f y z r))*‖B y z r‖≤MB)
    (hBc:∀ z,∑ y,∑' r,rootedWeight a (completeRadius d ρ y z (f y z r))*‖B y z r‖≤MB) :
    (∀ x,∑ z,∑ y,∑' t:L×R,
      rootedWeight a (completeRadius d ρ x z (e x y t.1++f y z t.2))*‖A x y t.1*B y z t.2‖≤3*MA*MB) ∧
    (∀ z,∑ x,∑ y,∑' t:L×R,
      rootedWeight a (completeRadius d ρ x z (e x y t.1++f y z t.2))*‖A x y t.1*B y z t.2‖≤3*MA*MB) := by
  let aa (x y:X):ℝ:=∑' l,rootedWeight (3*a) (completeRadius d ρ x y (e x y l))*‖A x y l‖
  let bb (y z:X):ℝ:=∑' r,rootedWeight a (completeRadius d ρ y z (f y z r))*‖B y z r‖
  have hpa (x y:X):0≤aa x y:=tsum_nonneg (fun _=>mul_nonneg (rootedWeight_nonneg _ _ (completeRadius_nonneg d ρ hd hρ0 _ _ _)) (norm_nonneg _))
  have hpb (y z:X):0≤bb y z:=tsum_nonneg (fun _=>mul_nonneg (rootedWeight_nonneg _ _ (completeRadius_nonneg d ρ hd hρ0 _ _ _)) (norm_nonneg _))
  have hterm (x y z:X) := (complete_path_product (A x y) (B y z)
    (fun l=>completeRadius d ρ x y (e x y l)) (fun r=>completeRadius d ρ y z (f y z r))
    (fun t=>completeRadius d ρ x z (e x y t.1++f y z t.2)) a ha
    (fun _=>completeRadius_nonneg d ρ hd hρ0 _ _ _)
    (fun _=>completeRadius_nonneg d ρ hd hρ0 _ _ _)
    (fun _=>completeRadius_nonneg d ρ hd hρ0 _ _ _)
    (fun t=>completeRadius_mul d ρ hd hρ0 ht hρ x y z (e x y t.1) (f y z t.2) (hF y z t.2))
    (hA x y) (hB y z)).2
  constructor
  · intro x
    calc
      _≤∑ z,∑ y,3*aa x y*bb y z := Finset.sum_le_sum (fun z _=>Finset.sum_le_sum (fun y _=>hterm x y z))
      _=∑ y,∑ z,3*aa x y*bb y z := Finset.sum_comm
      _=∑ y,3*aa x y*(∑ z,bb y z):=by simp_rw [Finset.mul_sum]
      _≤∑ y,3*aa x y*MB:=Finset.sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (hBr y) (mul_nonneg (by norm_num) (hpa x y)))
      _=3*(∑ y,aa x y)*MB:=by simp [Finset.mul_sum,Finset.sum_mul]
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAr x) (by norm_num)) hMB
  · intro z
    calc
      _≤∑ x,∑ y,3*aa x y*bb y z := Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun y _=>hterm x y z))
      _=∑ y,∑ x,3*aa x y*bb y z := Finset.sum_comm
      _=∑ y,3*(∑ x,aa x y)*bb y z:=by simp [Finset.mul_sum,Finset.sum_mul]
      _≤∑ y,3*MA*bb y z:=Finset.sum_le_sum (fun y _=>mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAc y) (by norm_num)) (hpb y z))
      _=3*MA*(∑ y,bb y z):=by simp [Finset.mul_sum]
      _≤_:=mul_le_mul_of_nonneg_left (hBc z) (by positivity)

end XuGap.ActualStationaryCompletePathRows948
end
#print axioms XuGap.ActualStationaryCompletePathRows948.complete_product_rows
