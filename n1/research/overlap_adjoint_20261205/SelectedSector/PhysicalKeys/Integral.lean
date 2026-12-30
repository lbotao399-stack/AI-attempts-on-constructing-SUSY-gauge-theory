import PhysicalKeys.HitRead
import SignedRows.WeightedInputs
import SignedRows.InfiniteInputs

/-! Commute the independently decorated signed sum with one original selected integral. Pay only the physical anchor costs at a prescribed output site. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance keysSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k e d x ratio score chart)

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {α s q W Bp δ h η : ℝ} {N l m b r M : ℕ} [NeZero m] [NeZero l]
    {I Out : Type} [Fintype Out] [LinearOrder Out] {n : I → ℕ}
    (Ao : Paths chart α (Fin N) Out) (Cp : Paths chart α (Fin N) (Fin N)) (cut : ℕ)
    (key : ∀ i, Fin (n i) ↪ Fin N) (a : chart → I → ℂ)
    (origin : Index) (root : I → Site (l*m)) (old : I → Finset (Site (l*m)))
    {U : chart → ActualFiniteSU2OverlapU01.Config (l*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (l*m)}
    {Z : Out → ActualFiniteSU2OverlapU01.Site (l*m)}
    {D : letter Ao Cp cut → chains (l*m)}

include o data in
theorem integral (g : assigned Ao Cp cut U X Z r D)
    (ha : 0 ≤ α) (hc : 0 ≤ δ) (pr : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (op : Ao.cap (s/W^3)) (p : Cp.cap (Bp*W^2)) (sq : squareRows Cp.price q)
    (hη : 0 ≤ η) [Countable I] (mo : MeasuredOwners V1 chart ratio score)
    (om : pathMeasurable Ao) (pc : pathMeasurable Cp)
    (mc : ∀ i, Measurable (fun u => a u i))
    (large : 2*δ*(tileCount M:ℝ) ≤ l) (pos : 0 < b) (fine : r ≤ 2*b)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
    (pay : anchorPay root old a r (widthCost s q 1 Bp/W^3) η n) :
    let F := fun v : roster Ao Cp cut key (s/W^3) q h =>
      selectedPayload G1 V1 β ratio score chart (payload Ao Cp cut key a v)
    let G := selectedPayload G1 V1 β ratio score chart
      (fun y u => ∑' i, a u i * wordRead (Ao.read u) (Cp.read u) (key i) h y)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    (∀ v y, Integrable (fun u => ρ u * F v y u)) ∧
    (∀ y, HasSum (fun v => ∫ u, ρ u * F v y u) (∫ u, ρ u * G y u)) ∧
    ∀ (j : ℕ) (z : Site m),
    (∑' v, ∑ y, ∫⁻ u, ENNReal.ofReal ((hit Ao Cp cut key old origin M j b r z δ X D v *
      residual Ao Cp cut key v) * ‖ρ u * F v y u‖)) ≤
      integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * hitCost l b M j δ η) := by
  letI : Countable (roster Ao Cp cut key (s/W^3) q h) :=
    roster_countable Ao Cp cut key ha pr cap hs op p q
  let f := fun v : roster Ao Cp cut key (s/W^3) q h => payload Ao Cp cut key a v
  have meas : ∀ v y, Measurable (f v y) := measured Ao Cp cut key a ha om pc mc
  have budget := full_price root old a (width_nn pr hs hb q) pay
  have price : 0 ≤ (Fintype.card (Site (l*m)):ℝ)*η := by positivity
  obtain ⟨_,hi,hm⟩ := infinite_inputs G1 V1 o data f price
    (plain Ao Cp cut key a ha pr cap hs hb cl op p sq budget) mo meas
  have eq (y : Finset Out) (u : chart) :
      (∑' v, f v y u) = ∑' i, a u i * wordRead (Ao.read u) (Cp.read u) (key i) h y :=
    (total Ao Cp cut key a ha pr cap hs hb cl op p sq budget u y).tsum_eq
  simp_rw [eq] at hm
  refine ⟨hi,hm,fun j z => ?_⟩
  let w := fun v : roster Ao Cp cut key (s/W^3) q h =>
    hit Ao Cp cut key old origin M j b r z δ X D v * residual Ao Cp cut key v
  have nn (v) : 0 ≤ w v := mul_nonneg (hitWeight_nn _ _ _ _ _ _) (Real.exp_pos _).le
  exact weighted_inputs G1 V1 o data f (hitCost_nn hη l b M j δ) mo meas w nn
    (reading_hit Ao Cp cut key root old g origin M j b z hc large pos fine hη base occ
      ha pr cap hs hb cl op p sq a pay)

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.integral
