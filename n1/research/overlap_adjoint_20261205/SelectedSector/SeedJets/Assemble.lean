import SeedJets.Inputs

/-! Convert physical velocities, held reads, physical row jets and moving determinant exponents to the full compulsory motion. -/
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

structure RowJets (N : ℕ) (u : E) (domain : Set (ι → ℝ)) (M P L : ℝ) : Prop where
  rate : 0 ≤ M
  rows : ∀ᶠ w in 𝓝 u, ∀ (z : domain) h,
    Physical N w M P (Real.sqrt (energy z.val)) (fun a => (X a).rows z.val h)
  cur : ∀ᶠ w in 𝓝 u, ∀ (z : domain) h i, priced N w M (P*Real.sqrt (energy z.val))
    (fun a => (X a).cur z.val h i)
  mean : ∀ᶠ w in 𝓝 u, ∀ (z : domain) h i, priced N w M (P*Real.sqrt (energy z.val))
    (fun a => (X a).mean z.val h i)
  frozen : ∀ z ∈ domain, ∀ w, (X w).sg z = (X u).sg z
  fixed : ∀ z ∈ domain, ∀ w i, (X w).likelihood z i = (X u).likelihood z i
  det : ∀ i, Sum.inr (.inl i) ∈ originalFullMandatoryAll851 (G).sites (G).r (G).kind (G).anchors →
    Exponent N u L (fun (z : domain) w => (X w).detLog z.val i)

include b cap payProfiles nearness meas in
theorem assemble (row : RowJets d X N u domain M P L) (hRaw : rawRate M P β ≤ L) :
    OwnerMotion G X N u β domain L := by
  refine native_motion G X row.rate row.rows row.cur row.mean meas
    (placed d (standard s) J T b.pay.radius nearness) hRaw row.frozen row.fixed row.det ?_
  intro i _
  filter_upwards [v.noise,v.links] with w hw he z
  simp_rw [v.exactValues z]
  exact (profile_price χ b.pay.size b.small v.noise_pos v.rate cap (hw z) (he z) i).enlarge
    (rate_nn χ N v.rate cap.1 v.noise_pos) payProfiles zero_le_one le_rfl

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.RowJets
#print axioms XuGap.SeedJets.assemble
