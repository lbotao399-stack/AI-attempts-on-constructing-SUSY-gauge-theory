import OccupiedCover.CompleteSupport

/-! Both endpoints of every read link, and the full projected test radius at either endpoint, stay in the fixed enlarged halo. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {n L d a b : ℕ} [NeZero n] [NeZero L]
    {X : Fin d → ActualFiniteSU2OverlapU01.Site (L*n)} {D : Fin d → chains (L*n)}
    {s : Finset (Site (L*n))}

theorem span_link {l : ActualFiniteSU2OverlapU01.Link (L*n)} (o : Index) :
    nativeSupDist (parent L n o (anchor l.1))
      (parent L n o (anchor (ActualFiniteSU2OverlapU01.advance l.1 l.2))) ≤ 1 := by
  have e : nativeSupDist (anchor l.1) (anchor (ActualFiniteSU2OverlapU01.advance l.1 l.2)) ≤ 1 :=
    route_radius l.1 [.inl l.2]
  exact parent_distance o (e.trans (by rw [one_mul]; exact Nat.pos_of_ne_zero (NeZero.ne L)))

theorem link_window (o : Index) (H : ℕ) (hb : 0 < b)
    {l : ActualFiniteSU2OverlapU01.Link (L*n)} (hl : covers X a D l.1) {z : Site n}
    (hz : nativeSupDist (parent L n o (anchor l.1)) z ≤ H*b ∨
      nativeSupDist (parent L n o (anchor (ActualFiniteSU2OverlapU01.advance l.1 l.2))) z ≤ H*b) :
    z ∈ thick L n o (H+1) b (attached s X D a) := by
  refine contains_window (all_reads hl) ?_
  rw [Nat.add_mul,one_mul]
  rcases hz with h|h
  · omega
  · have d := (distance_add _ _ _).trans (Nat.add_le_add (span_link (l := l) o) h)
    omega

theorem mask_window (o : Index) (H : ℕ)
    {z : Site n} {x : Site (L*n)} (hx : x ∈ s)
    (hz : nativeSupDist (parent L n o x) z ≤ H*b) :
    z ∈ thick L n o H b (attached s X D a) := contains_window (original_sites hx) hz

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.span_link
#print axioms XuGap.OccupiedCover.link_window
#print axioms XuGap.OccupiedCover.mask_window
