import XuGap.NativeStationaryMarkedRows947

/-! Actual ordered coefficient products on countable primitive rosters.
No cardinality factor for the retained source labels; finite physical
endpoint sum and absolute countable sum are kept distinct. -/
noncomputable section
namespace XuGap.ActualStationaryCountableMarkedProduct948
open scoped BigOperators
open XuGap.NativeStationaryMarkedGeometry947 XuGap.NativeStationaryInheritanceWeight947
variable {X L R:Type*} [Fintype X]

theorem positive_product_sum (A:L→ℝ) (B:R→ℝ) (ha:∀ l,0≤A l) (hb:∀ r,0≤B r)
    (hA:Summable A) (hB:Summable B) :
    Summable (fun t:L×R=>A t.1*B t.2) ∧
    (∑' t:L×R,A t.1*B t.2)=(∑' l,A l)*(∑' r,B r) := by
  have hn : 0≤(fun t:L×R=>A t.1*B t.2):=fun t=>mul_nonneg (ha _) (hb _)
  have hs : Summable (fun t:L×R=>A t.1*B t.2) := (summable_prod_of_nonneg hn).mpr
    ⟨fun l=>hB.mul_left (A l),by simp_rw [tsum_mul_left]; exact hA.mul_right _⟩
  exact ⟨hs,by rw [hs.tsum_prod]; simp_rw [tsum_mul_left]; rw [tsum_mul_right]⟩

omit [Fintype X] in
theorem countable_marked_product (d:X→X→ℝ) (hd:∀ x y,0≤d x y)
    (ht:∀ x y z,d x z≤d x y+d y z) (a:ℝ) (ha:0≤a)
    (A:L→ℂ) (B:R→ℂ) (e:L→List X) (f:R→List X)
    (x y z:X) (hF:∀ r,(f r).length≤2)
    (hA:Summable (fun l=>rootedWeight (3*a) (markedRadius d x y (e l))*‖A l‖))
    (hB:Summable (fun r=>rootedWeight a (markedRadius d y z (f r))*‖B r‖)) :
    Summable (fun t:L×R=>rootedWeight a (markedRadius d x z (e t.1++f t.2))*‖A t.1*B t.2‖) ∧
    (∑' t:L×R,rootedWeight a (markedRadius d x z (e t.1++f t.2))*‖A t.1*B t.2‖)≤
      3*(∑' l,rootedWeight (3*a) (markedRadius d x y (e l))*‖A l‖)*
      (∑' r,rootedWeight a (markedRadius d y z (f r))*‖B r‖) := by
  let aa : L→ℝ := fun l=>rootedWeight (3*a) (markedRadius d x y (e l))*‖A l‖
  let bb : R→ℝ := fun r=>rootedWeight a (markedRadius d y z (f r))*‖B r‖
  have hpos (l:L):0≤aa l:=mul_nonneg (rootedWeight_nonneg _ _ (marked_radius_nonneg d hd _ _ _)) (norm_nonneg _)
  have hposB (r:R):0≤bb r:=mul_nonneg (rootedWeight_nonneg _ _ (marked_radius_nonneg d hd _ _ _)) (norm_nonneg _)
  obtain ⟨hs,he⟩:=positive_product_sum aa bb hpos hposB hA hB
  have hmaj (t:L×R) :
      rootedWeight a (markedRadius d x z (e t.1++f t.2))*‖A t.1*B t.2‖≤3*(aa t.1*bb t.2) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (marked_product_weight d hd ht a ha x y z (e t.1) (f t.2) (hF t.2))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by unfold aa bb; ring)
  have hs' : Summable (fun t:L×R=>3*(aa t.1*bb t.2)) := hs.mul_left _
  have hu := Summable.of_nonneg_of_le (fun t:L×R=>mul_nonneg
       (rootedWeight_nonneg _ _ (marked_radius_nonneg d hd _ _ _)) (norm_nonneg _)) hmaj hs'
  refine ⟨hu,?_⟩
  calc
    _≤∑' t:L×R,3*(aa t.1*bb t.2):=hu.tsum_le_tsum hmaj hs'
    _=_:=by rw [tsum_mul_left,he]; ring

end XuGap.ActualStationaryCountableMarkedProduct948
end
#print axioms XuGap.ActualStationaryCountableMarkedProduct948.positive_product_sum
#print axioms XuGap.ActualStationaryCountableMarkedProduct948.countable_marked_product
