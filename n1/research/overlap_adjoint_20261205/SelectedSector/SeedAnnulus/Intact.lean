import SeedAnnulus.Range

/-! All annular fine and noise candidates and output flag locations within twice the radius satisfy their default tests on the original intact sample. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open SeedBudget NativeSchwartz ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (nativeSupDist faceDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open ActualNativeCurvatureChord851 (chord)
variable {l m : ℕ} [NeZero l] [NeZero m] {V U Q : Config m} {δ r t D W c : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)} {A₀ : Config (l*m)}
    {covered : Finset (Site (l*m))} {reg : Finset (Link (l*m))}
    {a : Link (l*m) → Fin 3 → ℝ}
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
variable {o : originalFullSeedComponent851 (sites l V δ fine block) r}
    {x : ActualNativeFaceSelectorBall851.Site m} (hr : 1 ≤ r)
    (inAnn : annulus (sites l V δ fine block) r o x = true)
    (sector : SeedJets.Intact l V δ r D W c t fine block covered reg A₀ U Q a)

include inAnn hr in
theorem clean {y : ActualNativeFaceSelectorBall851.Site m} (hy : dist x y ≤ 2*r) :
    y ∉ TreeSlice.locations l V δ fine block := by
  intro h
  obtain ⟨j,hj⟩ := (location_iff y).mp h
  exact (away inAnn (zero_le_one.trans hr) j y hj).not_ge hy

include inAnn hr in
theorem examined {y : ActualNativeFaceSelectorBall851.Site m} (hy : dist x y ≤ 2*r)
    (S : Finset (ActualNativeFaceSelectorBall851.Site m)) (h : y ∈ S) :
    SeedJets.near l V δ fine block (300*r) S := by
  obtain ⟨i,_,z,hz,hx⟩ := near inAnn
  exact ⟨y,h,z,(location_iff z).mpr ⟨i,hz⟩,
    (dist_triangle _ x _).trans (by rw [dist_comm y x]; linarith)⟩

include inAnn hr sector in
theorem default_fine (p : Plaquette (l*m)) (ht : 0 < t) (hD : 2*D ≤ 1)
    (hp : dist x (anchor (cell l m (center l) p.1)) ≤ 2*r) :
    TreeSlice.curvature A₀ p ≤ t := by
  have he : anchor (cell l m (center l) p.1) ∈ corners l m p :=
    Finset.mem_image_of_mem _ (by simp [incident])
  have hn : p ∉ fine := fun h => clean hr inAnn hp (TreeSlice.fine_base h)
  have hv := sector.upper p hn (examined hr inAnn hp _ he)
  linarith only [hv,mul_le_mul_of_nonneg_right hD ht.le]

include inAnn hr sector in
theorem default_noise (b : Link m) (hp : dist x (anchor b.1) ≤ 2*r) :
    TreeSlice.noise U Q b ≤ 2*(W*t) :=
  (sector.quiet b (fun h => clean hr inAnn hp (TreeSlice.block_base h))
    (examined hr inAnn hp _ (Finset.mem_insert_self _ _))).le

include inAnn hr in
theorem no_flag {y : Site m} (hy : dist x (anchor y) ≤ 2*r) :
    anchor y ∉ bad V δ := fun h => clean hr inAnn hy (TreeSlice.flags h)

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.clean
#print axioms XuGap.SeedAnnulus.examined
#print axioms XuGap.SeedAnnulus.default_fine
#print axioms XuGap.SeedAnnulus.default_noise
#print axioms XuGap.SeedAnnulus.no_flag
