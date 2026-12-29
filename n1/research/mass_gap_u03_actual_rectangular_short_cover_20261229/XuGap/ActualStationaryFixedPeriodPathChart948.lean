import XuGap.ActualStationaryFixedPeriodShortChart948

/-! The rooted lift is calculated from the literal finite tree-path
displacements, not an independent fitted endpoint coordinate. -/
noncomputable section
namespace XuGap.ActualStationaryFixedPeriodPathChart948
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryFixedPeriodShortChart948
variable {n:ℕ} [NeZero n] {I:Type*}

omit [NeZero n] in
theorem shift_fold (x:Site n) (l:List Index):
    l.foldl (torusShift n) x=torusShift n x l.sum:=by
  induction l generalizing x with
  | nil=>simp [torusShift_zero]
  | cons a l ih=>simp only [List.foldl_cons,List.sum_cons,ih,torusShift_add]

theorem sum_length_le (l:List Index):indexLength l.sum≤(l.map indexLength).sum:=by
  induction l with
  | nil=>simp [indexLength]
  | cons a l ih=>
    simp only [List.sum_cons,List.map_cons]
    exact (indexLength_add_le a l.sum).trans (add_le_add_left ih _)

structure TreePathRoster (root:Site n) (v:I → Site n) (D:ℝ) where
  path : I → List Index
  endpoint : ∀i,(path i).foldl (torusShift n) root=v i
  length_bound : ∀i,((path i).map indexLength).sum≤D

def TreePathRoster.chart {root:Site n} {v:I → Site n} {D:ℝ}
    (T:TreePathRoster root v D):RootedShortChart root v D where
  p:=fun i=>(T.path i).sum
  endpoint:=fun i=> (shift_fold root (T.path i)).symm.trans (T.endpoint i)
  radius:=fun i=> (sum_length_le (T.path i)).trans (T.length_bound i)

omit [NeZero n] in
theorem TreePathRoster.edge_exact {root:Site n} {v:I → Site n} {D E:ℝ}
    (T:TreePathRoster root v D) (hshort:2*D+E < (n:ℝ))
    (i j:I) (r:Index) (h:torusShift n (v i) r=v j) (he:indexLength r≤E):
    (T.path i).sum+r=(T.path j).sum:=
  T.chart.edge_lift hshort i j r h he

end XuGap.ActualStationaryFixedPeriodPathChart948
end
#print axioms XuGap.ActualStationaryFixedPeriodPathChart948.shift_fold
#print axioms XuGap.ActualStationaryFixedPeriodPathChart948.sum_length_le
#print axioms XuGap.ActualStationaryFixedPeriodPathChart948.TreePathRoster.edge_exact
