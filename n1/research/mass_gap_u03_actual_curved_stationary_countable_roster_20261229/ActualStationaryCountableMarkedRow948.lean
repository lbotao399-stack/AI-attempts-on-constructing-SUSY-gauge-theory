import XuGap.ActualStationaryCountableMarkedProduct948

/-! Full countable generated H_k product row/column budgets; finite
endpoints and distinct countable original labels never merged. -/
noncomputable section
namespace XuGap.ActualStationaryCountableMarkedRow948
open scoped BigOperators
open XuGap.NativeStationaryMarkedGeometry947 XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryCountableMarkedProduct948
variable {X L R:Type*} [Fintype X]

theorem countable_product_rows (d:X→X→ℝ) (hd:∀ x y,0≤d x y)
    (ht:∀ x y z,d x z≤d x y+d y z) (a:ℝ) (ha:0≤a)
    (A:X→X→L→ℂ) (B:X→X→R→ℂ) (e:X→X→L→List X) (f:X→X→R→List X)
    (hF:∀ y z r,(f y z r).length≤2)
    (hA:∀ x y,Summable (fun l=>rootedWeight (3*a) (markedRadius d x y (e x y l))*‖A x y l‖))
    (hB:∀ y z,Summable (fun r=>rootedWeight a (markedRadius d y z (f y z r))*‖B y z r‖))
    (MA MB:ℝ) (hMA:0≤MA) (hMB:0≤MB)
    (hAr:∀ x,∑ y,∑' l,rootedWeight (3*a) (markedRadius d x y (e x y l))*‖A x y l‖≤MA)
    (hAc:∀ y,∑ x,∑' l,rootedWeight (3*a) (markedRadius d x y (e x y l))*‖A x y l‖≤MA)
    (hBr:∀ y,∑ z,∑' r,rootedWeight a (markedRadius d y z (f y z r))*‖B y z r‖≤MB)
    (hBc:∀ z,∑ y,∑' r,rootedWeight a (markedRadius d y z (f y z r))*‖B y z r‖≤MB) :
    (∀ x,∑ z,∑ y,∑' t:L×R,
      rootedWeight a (markedRadius d x z (e x y t.1++f y z t.2))*‖A x y t.1*B y z t.2‖≤3*MA*MB) ∧
    (∀ z,∑ x,∑ y,∑' t:L×R,
      rootedWeight a (markedRadius d x z (e x y t.1++f y z t.2))*‖A x y t.1*B y z t.2‖≤3*MA*MB) := by
  let aa (x y:X):ℝ:=∑' l,rootedWeight (3*a) (markedRadius d x y (e x y l))*‖A x y l‖
  let bb (y z:X):ℝ:=∑' r,rootedWeight a (markedRadius d y z (f y z r))*‖B y z r‖
  have hpa (x y:X):0≤aa x y:=tsum_nonneg (fun _=>mul_nonneg (rootedWeight_nonneg _ _ (marked_radius_nonneg d hd _ _ _)) (norm_nonneg _))
  have hpb (y z:X):0≤bb y z:=tsum_nonneg (fun _=>mul_nonneg (rootedWeight_nonneg _ _ (marked_radius_nonneg d hd _ _ _)) (norm_nonneg _))
  have hterm (x y z:X) := (countable_marked_product d hd ht a ha (A x y) (B y z) (e x y) (f y z) x y z (hF y z)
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

end XuGap.ActualStationaryCountableMarkedRow948
end
#print axioms XuGap.ActualStationaryCountableMarkedRow948.countable_product_rows
