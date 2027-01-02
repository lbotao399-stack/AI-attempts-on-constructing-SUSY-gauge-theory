import SeedJets.Assemble

/-! A marked physical mandatory product. At a zero of a cutoff, the local estimates need only hold along surviving products. -/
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
open KernelJets (Physical Exponent rawRate energy)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {u : E} [Fintype ι] {domain : Set (ι → ℝ)}
    {L P M R Y : ℝ} {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (X : E → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))
variable (a₁ : Input (l := l) (m := m) (E := E) domain)
    (v : Moving χ X a₁ D W c t R N u)
    (b : Ready l s J T g₀ g r t c β)
    (cap : ProtectedIntegral.Uniform N c Y)
    (payProfiles : profileRate χ N R Y v.noise_pos ≤ L)
    (nearness : Near l V δ fine block tree r d)
    (meas : ∀ w, MeasuredOwners (X w) domain rat score)
variable (row : RowJets d X N u domain M P L) (hRaw : rawRate M P β ≤ L)
    (hn : 1 ≤ N) (effective : ‖β*(g:ℂ)^2‖ ≤ s.D)
    (source : ∀ᶠ w in 𝓝 u, ∀ z : domain, active (V := V) (δ := δ) (r := r) (fine := fine)
      (block := block) (tree := tree) a₁ D W c t z w →
      Nonempty (ReadAt (X w) (standard s) J T β z.val) ∧
      ∀ o, Energy (geometry l V δ fine block tree r d) (X w) (rates l (standard s) J T) t z.val o)
include b cap payProfiles nearness meas row hRaw hn effective source

theorem variation :
    KernelJets.Variation N u (ownerRate G N L) (fun _ => ownerProduct G β s.reserve t)
      (fun (z : domain) w => mandatory G (X w) β z.val) := by
  have o := assemble χ d s X a₁ v b cap payProfiles nearness meas row hRaw
  refine paid G X o hn (meas u) (placed d (standard s) J T b.pay.radius nearness) b.pay ?_
  filter_upwards [source] with w hw z
  exact support_from_rows χ d (standard s) (X w) b.pay effective v.fine_pos v.noise_pos
    v.broad_pos b.collar (v.exactValues z w) (hw z)

theorem derivative (z : domain) (k : ℕ) (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k (fun w => mandatory G (X w) β z.val) u‖ ≤
      (ownerRate G N L*energy z.val)^k * Real.exp (-β.re*s.reserve*t^2*
        (fine.card + (block.card + ((bad V δ).card:ℝ)))/2) := by
  have h := (variation χ d s X a₁ v b cap payProfiles nearness meas row hRaw hn effective source).atCenter z
  have e := h.2 k hk
  rw [physical_price] at e
  exact e

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.variation
#print axioms XuGap.SeedJets.derivative
