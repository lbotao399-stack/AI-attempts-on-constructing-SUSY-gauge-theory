import RetainedPaths.WordCover

/-! Native maximum distance on the actual periodic site grid, with the signed integer shifts kept through projection. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n] {x y z : Site n} {a b : ℕ}

theorem distance_le {r : Index} (e : torusShift x r = y) (h : ∀ i, |r i| ≤ (b:ℤ)) :
    nativeSupDist x y ≤ b := by
  classical
  exact Nat.find_min' (existsRadius _ _) ⟨r,e,h⟩

theorem distance_self (x : Site n) : nativeSupDist x x = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact distance_le (r := 0) (by ext i; simp [torusShift]) (by simp)

theorem distance_reverse (x y : Site n) : nativeSupDist y x ≤ nativeSupDist x y := by
  obtain ⟨r,e,hr⟩ := nativeSupSpec x y
  refine distance_le (r := -r) ?_ (fun i => by simpa using hr i)
  rw [← e]
  ext i
  simp [torusShift]

theorem distance_symm (x y : Site n) : nativeSupDist x y = nativeSupDist y x :=
  le_antisymm (distance_reverse _ _) (distance_reverse _ _)

theorem distance_add (x y z : Site n) :
    nativeSupDist x z ≤ nativeSupDist x y + nativeSupDist y z := by
  obtain ⟨r,e,hr⟩ := nativeSupSpec x y
  obtain ⟨s,f,hs⟩ := nativeSupSpec y z
  refine distance_le (r := r+s) ?_ (fun i => ?_)
  · rw [← f, ← e]
    ext i
    simp [torusShift,add_assoc]
  · rw [Pi.add_apply,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hr i) (hs i))

theorem in_ball : y ∈ actualSiteBall b x ↔ nativeSupDist x y ≤ b := by
  refine ⟨fun h => ?_, distInBall _ _ _⟩
  obtain ⟨r,_,hr⟩ := Finset.mem_image.mp h
  refine distance_le hr (fun i => ?_)
  change |((r i).val:ℤ)-(b:ℤ)| ≤ b
  have he := (r i).isLt
  rw [abs_le]
  omega

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.distance_le
#print axioms XuGap.OccupiedCover.distance_self
#print axioms XuGap.OccupiedCover.distance_reverse
#print axioms XuGap.OccupiedCover.distance_symm
#print axioms XuGap.OccupiedCover.distance_add
#print axioms XuGap.OccupiedCover.in_ball
