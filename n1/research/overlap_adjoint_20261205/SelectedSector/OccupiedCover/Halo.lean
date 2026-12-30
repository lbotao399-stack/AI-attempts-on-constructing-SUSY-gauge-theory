import OccupiedCover.Minimum
import OccupiedCover.Tiles
import OccupiedCover.Compress

/-! Compressed connected cover of the projected support, with every site of the full fixed halo included. The coefficient is independent of the period and the blocking width. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n L : ℕ} [NeZero n] [NeZero L] {b : ℕ}

def tileCount (H : ℕ) := (2*(10+H)+1)^4

theorem projected_halo (o : Index) {s : Finset (Site (L*n))} {a : ℕ}
    (hb : 0 < b) (ha : a ≤ 2*b) (H : ℕ) :
    coverNumber b (region (H*b) (s.image (parent L n o))) * L ≤
      tileCount H * (L + coverNumber a s) := by
  obtain ⟨K,hK,c,e⟩ := realize a s
  obtain ⟨w,_,hw,small⟩ := compress hK (Finset.Subset.refl _) hb ha L
  have d := region_expand (parent_cover o hw) (H*b)
  rw [← Nat.add_mul] at d
  obtain ⟨t,sub,h,j⟩ := trim ((parent_joins o hK).region (H*b))
    (d.trans (tile_region hb (10+H)))
  have u : s.image (parent L n o) ⊆ (region a K).image (parent L n o) :=
    Finset.image_mono _ c
  have r : region (H*b) (s.image (parent L n o)) ⊆ region b t :=
    (Finset.biUnion_subset_biUnion_of_subset_left _ u).trans j
  have cost := (pay_cover h r).trans ((Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => tiles_card (10+H) b _)))
  rw [← e]
  refine (Nat.mul_le_mul_right L cost).trans ?_
  rw [mul_comm _ ((2*(10+H)+1)^4),mul_assoc]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right L Finset.card_image_le).trans small)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.tileCount
#print axioms XuGap.OccupiedCover.projected_halo
