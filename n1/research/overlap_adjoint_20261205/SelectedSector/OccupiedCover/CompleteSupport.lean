import OccupiedCover.Attached

/-! Apply the compression estimate after joining all actual path centers. Fixed repair margins and empty walks have the same pre-width constant. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {n L d a b : ℕ} [NeZero n] [NeZero L]
    {X : Fin d → ActualFiniteSU2OverlapU01.Site (L*n)} {D : Fin d → chains (L*n)}
    {s : Finset (Site (L*n))}

def thick (L n : ℕ) [NeZero L] [NeZero n] (o : Index) (H b : ℕ)
    (v : Finset (Site (L*n))) :=
  region (H*b) (v.image (parent L n o))

theorem contains_window {v : Finset (Site (L*n))} {o : Index} {H : ℕ} {x : Site (L*n)}
    (hx : x ∈ v) {y : Site n} (u : nativeSupDist (parent L n o x) y ≤ H*b) :
    y ∈ thick L n o H b v := mem_region.mpr ⟨_,Finset.mem_image_of_mem _ hx,u⟩

theorem point {v : Finset (Site (L*n))} {o : Index} {H : ℕ} {x : Site (L*n)}
    (hx : x ∈ v) : parent L n o x ∈ thick L n o H b v :=
  contains_window hx ((distance_self _).trans_le (Nat.zero_le _))

theorem complete_cover (o : Index) (H : ℕ) (hb : 0 < b) (ha : a ≤ 2*b)
    (e : ∀ i, anchor (X i) ∈ s) (h : ∀ i, (D i).joins a (X i)) :
    coverNumber b (thick L n o H b (attached s X D a)) * L ≤
      tileCount H * (L + (coverNumber a s + ∑ i, (D i).size)) :=
  (projected_halo o hb ha H).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (attached_cover e h) _))

theorem component_price (o : Index) (H : ℕ) (hb : 0 < b) (ha : a ≤ 2*b)
    (e : ∀ i, anchor (X i) ∈ s) (h : ∀ i, (D i).joins a (X i))
    {v : Finset (Site n)} (sub : v ⊆ thick L n o H b (attached s X D a)) :
    L * coverNumber b v ≤ tileCount H * (L + coverNumber a s + ∑ i, (D i).size) := by
  rw [mul_comm L, add_assoc]
  exact (Nat.mul_le_mul_right L (cover_mono sub)).trans (complete_cover o H hb ha e h)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.thick
#print axioms XuGap.OccupiedCover.contains_window
#print axioms XuGap.OccupiedCover.point
#print axioms XuGap.OccupiedCover.complete_cover
#print axioms XuGap.OccupiedCover.component_price
