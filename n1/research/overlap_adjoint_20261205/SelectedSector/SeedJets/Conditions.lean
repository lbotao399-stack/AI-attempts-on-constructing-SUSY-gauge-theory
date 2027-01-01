import SeedJets.Visits

/-! Recover the genuine large and default restrictions on the H300 queries, the retained and suppressed coverage sites, and the injective chart on H304. -/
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
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
variable {U : Config m}

structure Intact (l : ℕ) [NeZero l] (V : Config m) (δ r D W c t : ℝ)
    (fine : Finset (Plaquette (l*m))) (block : Finset (Link m))
    (covered : Finset (Site (l*m))) (reg : Finset (Link (l*m)))
    (A : Config (l*m)) (U Q : Config m) (a : Link (l*m) → Fin 3 → ℝ) : Prop where
  lower : ∀ p ∈ fine, D*t < TreeSlice.curvature A p
  loud : ∀ b ∈ block, W*t < TreeSlice.noise U Q b
  upper : ∀ p ∉ fine, near l V δ fine block (300*r) (corners l m p) →
    TreeSlice.curvature A p < 2*(D*t)
  quiet : ∀ b ∉ block, near l V δ fine block (300*r) (locations (.inr b)) →
    TreeSlice.noise U Q b < 2*(W*t)
  checked : ∀ x ∉ covered, near l V δ fine block (300*r) {anchor (cell l m (AxialCopies.center l) x)} →
    anchor x ∉ bad A t
  guard : ∀ e ∈ reg, near l V δ fine block (304*r) (endpoints l m (AxialCopies.center l) e) →
    ‖a e‖ ≤ 2*c*t
  admissible : ∀ e ∈ reg, near l V δ fine block (304*r) (endpoints l m (AxialCopies.center l) e) →
    HeldChart.admissible (a e)
  density : ∀ e ∈ reg, near l V δ fine block (304*r) (endpoints l m (AxialCopies.center l) e) →
    haar (a e) = ((HeldChart.density (a e) / HeldChart.density 0:ℝ):ℂ)

theorem intact (hr : 0 ≤ r) (ht : 0 < t) (hD : 0 < D) (hW : 0 < W) (hc : 0 < c)
    (hw : 2*c*t < width) (nz : ∀ i, visits l V δ fine block reg r i →
      profile χ D W c t fine block covered reg A U Q a i ≠ 0) :
    Intact l V δ r D W c t fine block covered reg A U Q a := by
  have guard (e : ↥reg) (he : near l V δ fine block (304*r)
      (endpoints l m (AxialCopies.center l) e.val)) :=
    nz (.inr (.inr (.inr (.inl e)))) he
  constructor
  · intro p hp
    have h := nz (.inl p) (selected_fine hr p hp)
    simp only [profile,decide_eq_true hp] at h
    exact factor_large χ (mul_pos hD ht) (Real.sqrt_nonneg _) h
  · intro b hb
    have h := nz (.inr (.inl b)) (selected_noise hr b hb)
    simp only [profile,decide_eq_true hb] at h
    exact factor_large χ (mul_pos hW ht) (Real.sqrt_nonneg _) h
  · intro p hp he
    have h := nz (.inl p) he
    simp only [profile,decide_eq_false hp] at h
    exact factor_small χ (mul_pos hD ht) h
  · intro b hb he
    have h := nz (.inr (.inl b)) he
    simp only [profile,decide_eq_false hb] at h
    exact factor_small χ (mul_pos hW ht) h
  · intro x hx he
    exact coverage (nz (.inr (.inr (.inl x))) he) hx
  · intro e h he
    exact ProtectedIntegral.inside hc ht (guard ⟨e,h⟩ he)
  · intro e h he
    have b : ‖a e‖ ≤ 2*c*t := ProtectedIntegral.inside hc ht (guard ⟨e,h⟩ he)
    exact margin_exists.choose_spec.2 _ (b.trans (show 2*c*t ≤ 2*width by linarith only [hw,width_pos]))
  intro e h he
  have h0 : ProtectedIntegral.cutoff c t (a e) ≠ 0 := guard ⟨e,h⟩ he
  exact (haar_agrees hc ht hw (subset_tsupport _ h0)).self_of_nhds

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.Intact
#print axioms XuGap.SeedJets.intact
