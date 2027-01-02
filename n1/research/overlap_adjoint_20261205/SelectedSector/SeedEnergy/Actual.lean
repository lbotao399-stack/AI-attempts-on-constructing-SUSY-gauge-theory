import SeedEnergy.Stage

/-! On the support of the mandatory product the two physical energy estimates supply every original component. Derivatives through the fixed order retain the typed seed gain. -/
namespace XuGap.SeedEnergy
noncomputable section
open scoped BigOperators

open SeedJets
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
    [Fintype K] [Fintype A] [DecidableEq C] [DecidableEq F] [DecidableEq B]
    (d : Anchors m F B C K A H) (s : Choices) {J T : Type} [Fintype J] [Fintype T]
    {g₀ g : ℝ} {β : ℂ}
    {ι : Type} (W₀ : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))
    {z : ι → ℝ}
local notation "G" => geometry l V δ fine block tree r d
local notation "S" => regular l V δ fine block tree r
open KernelJets (Physical Exponent rawRate energy)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {u : E} [Fintype ι] {domain : Set (ι → ℝ)}
    {L P M R Y : ℝ} {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (X : E → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))
variable (a₁ : Input (l := l) (m := m) (E := E) domain)
    (v : Moving χ X a₁ D W c t R N u)
    (cap : ProtectedIntegral.Uniform N c Y)
    (nearness : Near l V δ fine block tree r d)
    (meas : ∀ w, MeasuredOwners (X w) domain rat score)
variable {nf nb nc nk na q : ℕ} {p : Comparison} {Z : ℝ}
    (hn : 1 ≤ N) (effective : ‖β*(g:ℂ)^2‖ ≤ s.D)
    (band : Band p g₀ g r t β)
    (locality : LocalRows d nf nb nc nk na)
    (choice : Late l s J T N (multiplicity l (Fintype.card H) nf nb nc nk na) (q+2)
      (coefficient χ N s.D P Y v.noise_pos) g₀ g r t c β)
    (zpos : 0 ≤ Z)
    (hM : M ≤ (1/g)^q*Z) (hR : R ≤ (1/g)^q*Z)
    (row : RowJets d X N u domain M P
      (coefficient χ N s.D P Y v.noise_pos*(1/g)^(q+2)*Z))
    (hr : 3 ≤ r) (small : r*t ≤ 1) (hD : 2*D ≤ 1)
    (hcost : SeedAnnulus.coefficient nc na L ≤ s.outer)
    (source : ∀ᶠ w in 𝓝 u, ∀ z : domain, active (V := V) (δ := δ) (r := r) (fine := fine)
      (block := block) (tree := tree) a₁ D W c t z w →
      Nonempty (ReadAt (X w) (standard s) J T β z.val) ∧
      Nonempty (Stage d s (X w) locality (a₁.held z) (a₁.current z w)
        (a₁.predictor z) D W t L g₀ z.val))

omit [NormedSpace ℝ E] [Fintype ι] in
include hr small hD hcost nearness source in
theorem required :
    ∀ᶠ w in 𝓝 u, ∀ z : domain, active (V := V) (δ := δ) (r := r) (fine := fine)
      (block := block) (tree := tree) a₁ D W c t z w →
      Nonempty (ReadAt (X w) (standard s) J T β z.val) ∧
      ∀ o, Energy G (X w) (rates l (standard s) J T) t z.val o := by
  filter_upwards [source] with w h
  intro z hz
  obtain ⟨a,b⟩ := h z hz
  exact ⟨a,fun _ => payment d s (X w) hr small hD hz locality hcost nearness J T b.some⟩

include cap nearness meas hn effective band locality choice zpos hM hR row hr small hD hcost source

theorem actual :
    KernelJets.Variation N u Z (fun _ => Real.exp (-p.δ*s.reserve*(t/g)^2*
      (fine.card + (block.card + ((bad V δ).card:ℝ)))/4))
        (fun (z : domain) w => mandatory G (X w) β z.val) := by
  apply SeedJets.actual χ d s X a₁ v cap nearness meas hn effective _
    band locality choice zpos hM hR row
  exact required d s X a₁ nearness locality hr small hD hcost source

theorem estimate (z : domain) (k : ℕ) (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k (fun w => mandatory G (X w) β z.val) u‖ ≤
      (Z*energy z.val)^k * Real.exp (-p.δ*s.reserve*(t/g)^2*
        (fine.card + (block.card + ((bad V δ).card:ℝ)))/4) :=
  ((actual χ d s X a₁ v cap nearness meas hn effective band locality choice zpos hM hR row
    hr small hD hcost source).atCenter z).2 k hk

end
end XuGap.SeedEnergy
#print axioms XuGap.SeedEnergy.required
#print axioms XuGap.SeedEnergy.actual
#print axioms XuGap.SeedEnergy.estimate
