import XuGap.NativeStationaryMarkedGeometry947
namespace XuGap.NativeStationaryMarkedRows947
noncomputable section
open scoped BigOperators
open XuGap.NativeStationaryMarkedGeometry947 XuGap.NativeStationaryInheritanceWeight947
variable {X L R:Type*} [Fintype X] [Fintype L] [Fintype R]

/-- Full ordered generated marks remain as distinguishable labels
after finite kernel convolution. This is the explicit Eq(4) row
closure with connected radius; no independent source histories. -/
theorem marked_product_row (d:X→X→ℝ) (hd:∀ x y,0≤d x y)
    (htri:∀ x y z,d x z≤d x y+d y z) (a:ℝ) (ha:0≤a)
    (A:X→X→L→ℂ) (B:X→X→R→ℂ)
    (e:X→X→L→List X) (f:X→X→R→List X)
    (hF:∀ y z r,(f y z r).length≤2)
    (MA MB:ℝ) (_hMA:0≤MA) (hMB:0≤MB)
    (hA:∀ x,∑ y,∑ l,rootedWeight (3*a) (markedRadius d x y (e x y l))*‖A x y l‖≤MA)
    (hB:∀ y,∑ z,∑ r,rootedWeight a (markedRadius d y z (f y z r))*‖B y z r‖≤MB)
    (x:X):
    (∑ y,∑ l,∑ z,∑ r,
      rootedWeight a (markedRadius d x z (e x y l++f y z r))*‖A x y l*B y z r‖)≤3*MA*MB:=by
  let A':X→X→L→ℝ:=fun x y l=>rootedWeight (3*a) (markedRadius d x y (e x y l))*‖A x y l‖
  let B':X→X→R→ℝ:=fun y z r=>rootedWeight a (markedRadius d y z (f y z r))*‖B y z r‖
  have hA'(y:X)(l:L):0≤A' x y l:=by
    unfold A';exact mul_nonneg (rootedWeight_nonneg _ _ (marked_radius_nonneg d hd _ _ _)) (norm_nonneg _)
  have hPoint(y:X)(l:L)(z:X)(r:R):
      rootedWeight a (markedRadius d x z (e x y l++f y z r))*‖A x y l*B y z r‖≤
      3*A' x y l*B' y z r:=by
    rw [norm_mul]
    have h:=mul_le_mul_of_nonneg_right
      (marked_product_weight d hd htri a ha x y z (e x y l) (f y z r) (hF y z r))
      (mul_nonneg (norm_nonneg (A x y l)) (norm_nonneg (B y z r)))
    exact h.trans_eq (by unfold A' B';ring)
  have hInner(y:X)(l:L): (∑ z,∑ r,3*A' x y l*B' y z r)≤3*A' x y l*MB:=by
    simp_rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hB y) (mul_nonneg (by norm_num) (hA' y l))
  calc
    _≤∑ y,∑ l,∑ z,∑ r,3*A' x y l*B' y z r:=
      Finset.sum_le_sum fun y _=>Finset.sum_le_sum fun l _=>Finset.sum_le_sum fun z _=>Finset.sum_le_sum fun r _=>hPoint y l z r
    _≤∑ y,∑ l,3*A' x y l*MB:=Finset.sum_le_sum fun y _=>Finset.sum_le_sum fun l _=>hInner y l
    _=3*(∑ y,∑ l,A' x y l)*MB:=by simp_rw [Finset.mul_sum,Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA x) (by norm_num)) hMB

/-- Reindexing the complete output register by final endpoint first
does not discard any ordered intermediate or source label. -/
theorem marked_product_endpoint_reindex (g:X→L→X→R→ℝ):
    (∑ y,∑ l,∑ z,∑ r,g y l z r)=(∑ z,∑ y,∑ l,∑ r,g y l z r):=by
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  -- reorder the intermediate two finite sums through the final sum
  calc
    (∑ l,∑ y,∑ z,∑ r,g y l z r)=∑ l,∑ z,∑ y,∑ r,g y l z r:=by
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_comm
    _=_:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_comm

end
end XuGap.NativeStationaryMarkedRows947
#print axioms XuGap.NativeStationaryMarkedRows947.marked_product_row
#print axioms XuGap.NativeStationaryMarkedRows947.marked_product_endpoint_reindex
