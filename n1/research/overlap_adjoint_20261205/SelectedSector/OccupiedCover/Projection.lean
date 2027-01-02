import OccupiedCover.Block
import OccupiedCover.Connected

/-! The true block projection preserves a nearest-neighbor edge or collapses it. A larger integer neighborhood is allowed before the covering balls are chosen. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n L : ℕ} [NeZero n] [NeZero L] {b : ℕ}

theorem parent_edge (o : Index) {x y : Site (L*n)} (h : neighbor x y) :
    neighbor (parent L n o x) (parent L n o y) := by
  obtain ⟨d,i,e⟩ := h
  have lp : 0 < L := Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨parent_distance o (d.trans (by omega)),i,fun j u => ?_⟩
  simp [parent,e j u]

theorem parent_joins (o : Index) {s : Finset (Site (L*n))} (h : joins s) :
    joins (s.image (parent L n o)) := by
  intro P e x hx y hy g
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  exact h (P ∘ parent L n o) (fun k hk l hl u => e _ (Finset.mem_image_of_mem _ hk)
    _ (Finset.mem_image_of_mem _ hl) (parent_edge o u)) i hi j hj g

theorem parent_cover (o : Index) {s t : Finset (Site (L*n))} (h : s ⊆ region (b*L) t) :
    s.image (parent L n o) ⊆ region b (t.image (parent L n o)) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,d⟩ := mem_region.mp (h hi)
  exact mem_region.mpr ⟨_,Finset.mem_image_of_mem _ hj,parent_distance o d⟩

theorem region_expand {s t : Finset (Site n)} (h : s ⊆ region b t) (r : ℕ) :
    region r s ⊆ region (b+r) t := by
  intro x hx
  obtain ⟨v,hv,e⟩ := mem_region.mp hx
  obtain ⟨u,hu,d⟩ := mem_region.mp (h hv)
  exact mem_region.mpr ⟨u,hu,(distance_add _ _ _).trans (add_le_add d e)⟩

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.parent_edge
#print axioms XuGap.OccupiedCover.parent_joins
#print axioms XuGap.OccupiedCover.parent_cover
#print axioms XuGap.OccupiedCover.region_expand
