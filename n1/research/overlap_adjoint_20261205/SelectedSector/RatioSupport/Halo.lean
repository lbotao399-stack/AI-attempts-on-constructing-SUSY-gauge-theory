import RatioSupport.Bridge

/-! Charge a full multiple of the native radius at every read. The trimmed cover has connected union even when the halo wraps. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}

theorem halo (hr : 0 < r) (H : ℕ) (x : Site m) :
    coverNumber r (actualSiteBall (H*r) x) ≤ (2*H+1)^4 := by
  have sub : actualSiteBall (H*r) x ⊆ region r (tiles H r x) :=
    fun _ h => tile hr (in_ball.mp h)
  obtain ⟨u,h,j,b⟩ := trim (ball_joins _ _) sub
  exact (pay_cover j b).trans ((Finset.card_le_card h).trans (tiles_card H r x))

theorem attach (hr : 0 < r) (H : ℕ) {s : Finset (Site m)} (hy : y ∈ s) (x : Site m) :
    coverNumber r (actualSiteBall (H*r) x ∪ s) * r ≤
      ((2*H+1)^4 + 1)*r + nativeSupDist x y + coverNumber r s * r := by
  let t := actualSiteBall (H*r) x
  have a := cover_union (s:=t) (t:={x,y}) r (center _ x) (by simp)
  have b := cover_union (s:=t ∪ {x,y}) (t:=s) r (by simp : y ∈ (t ∪ {x,y})) hy
  have sub : t ∪ s ⊆ (t ∪ {x,y}) ∪ s := Finset.union_subset_union Finset.subset_union_left
    (Finset.Subset.refl _)
  refine (Nat.mul_le_mul_right r ((cover_mono sub).trans (b.trans
    (Nat.add_le_add_right (a.trans (Nat.add_le_add_right (halo hr H x) _)) _)))).trans ?_
  simp only [Nat.add_mul,one_mul]
  have h := bridge hr x y
  omega

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.halo
#print axioms XuGap.RatioSupport.attach
