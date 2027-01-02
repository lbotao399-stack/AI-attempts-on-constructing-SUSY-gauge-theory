import ConnectedGas.TestWeight
import ConnectedGas.Measured
import ConnectedGas.Aggregate
import PhysicalKeys.Integral

/-! Integrate the full signed exponential on the one selected owner chart, then bound the connected decorated subseries at every cutoff and prescribed site. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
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
local instance gasSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
theorem selected_series (g : assigned Ao Cp cut U X Z r D)
    (ha : 0 ≤ α) (hc : 0 ≤ δ) (pr : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (op : Ao.cap (s/W^3)) (p : Cp.cap (Bp*W^2)) (sq : squareRows Cp.price q)
    (hη : 0 ≤ η) [Countable I] (mo : MeasuredOwners V1 chart ratio score)
    (om : pathMeasurable Ao) (pc : pathMeasurable Cp)
    (mc : ∀ i, Measurable (fun u => a u i))
    (large : 2*(δ+1)*(tileCount M:ℝ) ≤ l) (pos : 0 < b) (fine : r ≤ 2*b)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
    (pay : anchorPay root old a r (widthCost s q 1 Bp/W^3) η n)
    (j : ℕ) (small : (2*(b:ℝ)+1)^4 * hitCost l b M j (δ+1) η ≤ 1) :
    let Fv := fun v : series (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h) =>
      selectedPayload G1 V1 β ratio score chart
        (fun y u => ordered Ao Cp cut key a v.2 u y)
    let Gv := selectedPayload G1 V1 β ratio score chart
      (fun y u => ∑' v : series (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
        ordered Ao Cp cut key a v.2 u y)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let J := hitCost l b M j (δ+1) η
    (∀ v y, Integrable (fun u => ρ u * Fv v y u)) ∧
    (∀ y, HasSum (fun v => ∫ u, ρ u * Fv v y u) (∫ u, ρ u * Gv y u)) ∧
    ∀ (i : ℕ) (z : Site m),
    (∑' v : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h), ∑ y, ∫⁻ u,
      ENNReal.ofReal (testWeight Ao Cp cut key old origin M j b r z δ i X D v *
        ‖ρ u * Fv ⟨v.1+1,v.2⟩ y u‖)) ≤
      integralPrice β Kc Dc ac R S k e x
        (ownerProduct G1 β c t * (J * ((2*(b:ℝ)+1)^4 * J)^i)) := by
  letI : Countable (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h) :=
    roster_countable Ao Cp cut key ha pr cap hs op p q
  let f := fun v : series (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h) =>
    fun y u => ordered Ao Cp cut key a v.2 u y
  have meas : ∀ v y, Measurable (f v y) := fun v y =>
    ordered_measured Ao Cp cut key ha ((pow_pos pr 3).trans_le cap) om pc a mc v.2 y
  have budget := full_price root old a (width_nn pr hs hb q) pay
  obtain ⟨_,hi,hm⟩ := infinite_inputs G1 V1 o data f (Real.exp_pos _).le
    (fun u => finite_volume Ao Cp cut key ha pr cap hs hb cl op p sq a u (budget u)) mo meas
  refine ⟨hi,hm,fun i z => ?_⟩
  let w := testWeight Ao Cp cut key (s := s/W^3) (q := q) (h := h) old origin M j b r z δ i X D
  have nn (v) : 0 ≤ w v := testWeight_nn Ao Cp cut key old origin M j b z i X D v
  have cost := hitCost_nn hη l b M j (δ+1)
  exact weighted_inputs G1 V1 o data
    (fun v : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h) => f ⟨v.1+1,v.2⟩)
    (mul_nonneg cost (pow_nonneg (mul_nonneg (by positivity) cost) i)) mo
    (fun _ => meas _) w nn (finite_hits Ao Cp cut key root old g origin M j b z hc large
      pos fine hη base occ ha pr cap hs hb cl op p sq small a pay i)

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.selected_series
