import SeedJets.Conditions

/-! Nonzero values of the original mandatory product enforce precisely the needed local profile implications at this sample. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget
open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open AxialCopies (bad incident cell)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
open Filter Topology WickJets
open FrozenLog (Profile)
open ActualNativeCurvatureChord851 (chord)
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
    (χ : Profile) {c D W : ℝ} {A₀ : Config (l*m)} {Q : Config m}
    {covered : Finset (Site (l*m))} {reg : Finset (Link (l*m))}
    {a : Link (l*m) → Fin 3 → ℝ} {U : Config m}
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
open ActualGeneratedComponentIntegrated851 ActualEnergyOccurrence851 ActualSelectedEnergyRoster851
open ActualGeneratedMandatorySplit851
open GroupedPaths
open KernelJets (mandatory withoutProfiles ownerRate OwnerMotion)
variable {F B C K A H : Type} [Fintype H] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [DecidableEq C]
    (d : Anchors m F B C K A H) (s : Choices) {J T : Type} [Fintype J] [Fintype T]
    {g₀ g : ℝ} {β : ℂ}
    {ι : Type} (W₀ : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))
    {z : ι → ℝ}
local notation "G" => geometry l V δ fine block tree r d
local notation "S" => regular l V δ fine block tree r

theorem enforced (hr : 0 ≤ r) (ht : 0 < t) (hD : 0 < D) (hW : 0 < W) (hc : 0 < c)
    (hw : 2*c*t < width)
    (e : W₀.profile z = profile χ D W c t fine block covered S A₀ U Q a)
    (nz : mandatory G W₀ β z ≠ 0) :
    Intact l V δ r D W c t fine block covered S A₀ U Q a := by
  apply intact χ hr ht hD hW hc hw
  intro i hi
  rw [← e]
  exact required G W₀ nz i ((nearby i).mp hi)

theorem support_from_rows (pay : Paid (rates l s J T) g₀ g r t β)
    (hβ : ‖β*(g:ℂ)^2‖ ≤ s.D) (hD : 0 < D) (hW : 0 < W) (hc : 0 < c) (hw : 2*c*t < width)
    (e : W₀.profile z = profile χ D W c t fine block covered S A₀ U Q a)
    (hs : Intact l V δ r D W c t fine block covered S A₀ U Q a →
      Nonempty (ReadAt W₀ s J T β z) ∧ ∀ o, Energy G W₀ (rates l s J T) t z o)
    (nz : mandatory G W₀ β z ≠ 0) :
    SeedBudget.Supported G W₀ (rates l s J T) g₀ t z := by
  obtain ⟨⟨a⟩,b⟩ := hs (enforced χ d W₀ (zero_le_one.trans pay.radius) pay.size hD hW hc hw e nz)
  exact SeedBudget.supported d s W₀ pay hβ z a b

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.enforced
#print axioms XuGap.SeedJets.support_from_rows
