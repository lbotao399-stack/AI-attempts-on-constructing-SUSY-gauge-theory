import Guarded.Queries
import Guarded.TwoTails
import Guarded.AllChoices
import Guarded.Plateaus

/-! A single selected integral with explicit guards and both tails. The price uses the old Gaussian event exactly once. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open GroupedPaths
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr Out J : Type} [Fintype Out] [DecidableEq J]
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype χ]
local instance guardReadingSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : J × χ ↪ ι) (pre : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord pre) d x ratio score chart)

open SignedRows RetainedPaths ConnectedGas PhysicalKeys
open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {α s q W Bp δ h η : ℝ} {N l m b r M : ℕ} [NeZero m] [NeZero l]
    {I : Type} [LinearOrder Out] {n : I → ℕ}
    (Ao : Paths chart α (Fin N) Out) (Cp : Paths chart α (Fin N) (Fin N)) (cut : ℕ)
    (key : ∀ i, Fin (n i) ↪ Fin N) (a : chart → I → ℂ)
    (origin : Index) (root : I → Site (l*m)) (old : I → Finset (Site (l*m)))
    {U : chart → ActualFiniteSU2OverlapU01.Config (l*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (l*m)}
    {Z : Out → ActualFiniteSU2OverlapU01.Site (l*m)}
    {D : letter Ao Cp cut → chains (l*m)}

variable [Fintype J] (links : J ↪ ActualFiniteSU2OverlapU01.Link (l*m))
    (blocked : Seed → Finset (Site m)) {R₁ μ : ℝ}
    (target : Finset Out → chart → ℂ)

def reading (s q h : ℝ) (M b r j : ℕ) (δ η μ R₁ : ℝ)
    (X : Fin N → ActualFiniteSU2OverlapU01.Site (l*m))
    (D : letter Ao Cp cut → chains (l*m)) : Prop :=
  let record := queries Ao Cp cut key (s := s) (q := q) (h := h) old origin M b r links X D
  let inner := fun j (u : chart) => radial coord (2*R) (8*R) j u.val
  let rare := fun j (u : chart) => radial coord R R₁ j u.val
  let guardsByWord := fun v : series (PhysicalKeys.roster Ao Cp cut key s q h) => record ∘ v.2
  let Fv := fun v : choices guardsByWord => selectedPayload G1 V1 β ratio score chart
    (fun y u => part blocked (guardsByWord v.1) inner rare u
      (ordered Ao Cp cut key a v.1.2 u y) v.2)
  let Gv := selectedPayload G1 V1 β ratio score chart target
  let ρ := MagneticGrid.originalJoinedDensity944 Q β
  let hit := hitCost l b (M+600) j ((δ+1)+1) η
  (∀ v y, Integrable (fun u => ρ u * Fv v y u)) ∧
  (∀ y, HasSum (fun v => ∫ u, ρ u * Fv v y u) (∫ u, ρ u * Gv y u)) ∧
  ∀ (i k₀ : ℕ) (z : Site m),
    (∑' v : orders (PhysicalKeys.roster Ao Cp cut key s q h),
      ENNReal.ofReal (testWeight Ao Cp cut key old origin (M+600) j b r z δ i X D v) *
        (∑ p with k₀ ≤ (fresh (record ∘ v.2) pre p).card,
          ∑ y, ∫⁻ u, ENNReal.ofReal ‖ρ u * Fv ⟨⟨v.1+1,v.2⟩,p⟩ y u‖)) ≤
      ENNReal.ofReal (Real.exp (-(μ*k₀))) * integralPrice β Kc Dc ac R S k (embed coord pre) x
        (ownerProduct G1 β c t * (hit * ((2*(b:ℝ)+1)^4 * hit)^i))

end
end XuGap.Guarded
#print axioms XuGap.Guarded.reading
