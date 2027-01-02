import OccupiedCover.ChainBalls

/-! Keep the old support even for internal contractions. Each of the two native chains is attached to its physical occurrence site. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {m d : ℕ} [NeZero m] {a : ℕ}
    {X : Fin d → ActualFiniteSU2OverlapU01.Site m} {D : Fin d → chains m}
    {s : Finset (Site m)}

def attached (s : Finset (Site m)) (X : Fin d → ActualFiniteSU2OverlapU01.Site m)
    (D : Fin d → chains m) (a : ℕ) :=
  s ∪ Finset.univ.biUnion (fun i => region a (centers (X i) (D i)))

theorem original_sites : s ⊆ attached s X D a := Finset.subset_union_left

theorem all_reads {y : ActualFiniteSU2OverlapU01.Site m} (r : covers X a D y) :
    anchor y ∈ attached s X D a := by
  obtain ⟨i,e⟩ := r
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,read_inside e⟩)

theorem attached_cover (e : ∀ i, anchor (X i) ∈ s) (h : ∀ i, (D i).joins a (X i)) :
    coverNumber a (attached s X D a) ≤ coverNumber a s + ∑ i, (D i).size := by
  have sub (i) : ∃ x ∈ s, x ∈ region a (centers (X i) (D i)) :=
    ⟨_,e i,inside a _ (by simp [centers])⟩
  exact (many_hits _ Finset.univ (fun i => centers_joins (h i)) sub).trans
    (Nat.add_le_add_left (Finset.sum_le_sum (fun _ _ => centers_card _ _)) _)

theorem complete_read {Ω Y : Type} [LinearOrder Y] {α χ : ℝ} {k : ℕ}
    {U : Ω → ActualFiniteSU2OverlapU01.Config m}
    {A : GroupedPaths.Paths Ω α (Fin d) Y} {C : GroupedPaths.Paths Ω α (Fin d) (Fin d)}
    {Z : Y → ActualFiniteSU2OverlapU01.Site m} {τ : ∀ i, label A C k i}
    (h : footprints U X Z a χ τ D) [Fintype Y] (u v : Ω)
    (he : ∀ l : ActualFiniteSU2OverlapU01.Link m, anchor l.1 ∈ attached s X D a → U u l = U v l)
    (t : ℝ) (y : Finset Y) :
    scaled A C k t τ u y = scaled A C k t τ v y :=
  h.read u v (fun l r => he l (all_reads r)) t y

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.attached
#print axioms XuGap.OccupiedCover.original_sites
#print axioms XuGap.OccupiedCover.all_reads
#print axioms XuGap.OccupiedCover.attached_cover
#print axioms XuGap.OccupiedCover.complete_read
