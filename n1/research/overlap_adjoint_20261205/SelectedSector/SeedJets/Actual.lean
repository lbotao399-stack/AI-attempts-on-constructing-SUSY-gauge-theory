import SeedJets.Kinematics

/-! The differentiated November (11.5) bound on the full physical roster. Through the fixed order, only the chosen residual direction scale and one quadratic Gaussian moment per derivative remain. -/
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
    (cap : ProtectedIntegral.Uniform N c Y)
    (nearness : Near l V δ fine block tree r d)
    (meas : ∀ w, MeasuredOwners (X w) domain rat score)
variable {nf nb nc nk na q : ℕ} {p : Comparison} {Z : ℝ}
    (hn : 1 ≤ N) (effective : ‖β*(g:ℂ)^2‖ ≤ s.D)
    (source : ∀ᶠ w in 𝓝 u, ∀ z : domain, active (V := V) (δ := δ) (r := r) (fine := fine)
      (block := block) (tree := tree) a₁ D W c t z w →
      Nonempty (ReadAt (X w) (standard s) J T β z.val) ∧
      ∀ o, Energy (geometry l V δ fine block tree r d) (X w) (rates l (standard s) J T) t z.val o)
    (band : Band p g₀ g r t β)
    (locality : LocalRows d nf nb nc nk na)
    (choice : Late l s J T N (multiplicity l (Fintype.card H) nf nb nc nk na) (q+2)
      (coefficient χ N s.D P Y v.noise_pos) g₀ g r t c β)
    (zpos : 0 ≤ Z)
    (hM : M ≤ (1/g)^q*Z) (hR : R ≤ (1/g)^q*Z)
    (row : RowJets d X N u domain M P
      (coefficient χ N s.D P Y v.noise_pos*(1/g)^(q+2)*Z))
include cap nearness meas hn effective source band locality choice zpos hM hR row

theorem actual :
    KernelJets.Variation N u Z (fun _ => Real.exp (-p.δ*s.reserve*(t/g)^2*
      (fine.card + (block.card + ((bad V δ).card:ℝ)))/4))
        (fun (z : domain) w => mandatory G (X w) β z.val) := by
  have pr := kinematic_rate χ N s.D P v.noise_pos (Y := Y)
    band.coupling choice.unit v.rate hR
  have ra := physical_rate χ N Y P v.noise_pos band.coupling choice.unit effective row.rate hM
  have h := variation χ d s X a₁ v choice.toReady cap pr nearness meas row ra hn effective source
  exact weaken d locality band hn s.reserve_pos zpos ((rate_nn χ N v.rate cap.1 v.noise_pos).trans pr)
    le_rfl choice.charge h

theorem estimate (z : domain) (k : ℕ) (hk : k ≤ N) :
    ‖iteratedFDeriv ℝ k (fun w => mandatory G (X w) β z.val) u‖ ≤
      (Z*energy z.val)^k * Real.exp (-p.δ*s.reserve*(t/g)^2*
        (fine.card + (block.card + ((bad V δ).card:ℝ)))/4) :=
  ((actual χ d s X a₁ v cap nearness meas hn effective source band locality choice zpos hM hR row
    ).atCenter z).2 k hk

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.actual
#print axioms XuGap.SeedJets.estimate
