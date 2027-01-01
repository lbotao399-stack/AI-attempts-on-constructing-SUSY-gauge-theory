import SeedJets.Partition

/-! Original compulsory profile values at one physical sample. The coverage site retains the chosen incoming supports even when its indicator is suppressed. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget
open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
open Filter Topology WickJets
open FrozenLog (Profile)
open ActualNativeCurvatureChord851 (chord)
variable (χ : Profile) {c D W : ℝ} {A : Config (l*m)} {Q : Config m}
    {covered : Finset (Site (l*m))} {reg : Finset (Link (l*m))}
    {a : Link (l*m) → Fin 3 → ℝ}

def test (covered : Finset (Site (l*m))) (A : Config (l*m)) (t : ℝ)
    (x : Site (l*m)) : ℂ := by
  classical
  exact if x ∈ covered ∨ anchor x ∉ bad A t then 1 else 0

def profile (D W c t : ℝ) (fine : Finset (Plaquette (l*m))) (block : Finset (Link m))
    (covered : Finset (Site (l*m))) (reg : Finset (Link (l*m))) (A : Config (l*m))
    (V Q : Config m) (a : Link (l*m) → Fin 3 → ℝ) : Profiles l m reg → ℂ
  | .inl p => factor χ (decide (p ∈ fine)) (D*t) (TreeSlice.curvature A p)
  | .inr (.inl b) => factor χ (decide (b ∈ block)) (W*t) (TreeSlice.noise V Q b)
  | .inr (.inr (.inl x)) => test covered A t x
  | .inr (.inr (.inr (.inl e))) => ProtectedIntegral.cutoff c t (a e.val)
  | .inr (.inr (.inr (.inr e))) => haar (a e.val)

theorem profile_unit (i : Profiles l m reg) :
    ‖profile χ D W c t fine block covered reg A V Q a i‖ ≤ 1 := by
  rcases i with p|b|x|e|e
  · exact factor_unit _ _ _ _
  · exact factor_unit _ _ _ _
  · classical
    rw [profile,test]
    split <;> simp
  · exact ProtectedIntegral.unit _ _ _
  exact haar_unit _

theorem coverage {x : Site (l*m)} (h : test covered A t x ≠ 0) (u : x ∉ covered) :
    anchor x ∉ bad A t := by
  classical
  intro hx
  apply h
  simp [test,u,hx]

theorem broad {e : ↥reg} (hc : 0 < c) (ht : 0 < t)
    (h : profile χ D W c t fine block covered reg A V Q a (.inr (.inr (.inr (.inl e)))) ≠ 0) :
    ‖a e.val‖ ≤ 2*c*t :=
  ProtectedIntegral.inside hc ht h

theorem ratio {e : ↥reg} (hc : 0 < c) (ht : 0 < t) (hs : 2*c*t < width)
    (h : profile χ D W c t fine block covered reg A V Q a (.inr (.inr (.inr (.inl e)))) ≠ 0) :
    profile χ D W c t fine block covered reg A V Q a (.inr (.inr (.inr (.inr e)))) =
      ((HeldChart.density (a e.val) / HeldChart.density 0:ℝ):ℂ) := by
  exact (haar_agrees hc ht hs (subset_tsupport _ h)).self_of_nhds

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.test
#print axioms XuGap.SeedJets.profile
#print axioms XuGap.SeedJets.profile_unit
#print axioms XuGap.SeedJets.coverage
#print axioms XuGap.SeedJets.broad
#print axioms XuGap.SeedJets.ratio
