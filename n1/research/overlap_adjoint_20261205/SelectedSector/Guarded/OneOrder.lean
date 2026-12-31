import Guarded.Bill

/-! Charge all simultaneous selections of one decorated word against its actual union cover. Keep the original joined density. -/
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
local instance oneWordSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
variable (assignment : assigned Ao Cp cut U X Z r D)
    (ha : 0 ≤ α) (pp : 0 ≤ δ) (pr : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (op : Ao.cap (s/W^3)) (p : Cp.cap (Bp*W^2)) (sq : squareRows Cp.price q)
    (mo : MeasuredOwners V1 chart ratio score)
    (om : pathMeasurable Ao) (pc : pathMeasurable Cp)
    (mc : ∀ i, Measurable (fun u => a u i))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ z i, ‖a z i‖ ≤ w i)
    (blocked : Seed → Finset (Site m))
    (record : PhysicalKeys.roster Ao Cp cut key (s/W^3) q h → Record (Site m) J)
    (inner rare : J → chart → ℝ)
    (mi : ∀ j, Measurable (inner j)) (mr : ∀ j, Measurable (rare j))
    (hi : ∀ j z, inner j z ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ j z, rare j z ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j z, rare j z ≠ 0 → inner j z = 1)
    (vanish : ∀ j (z : chart), ¬ large coord R z.val j → rare j z = 1)
    {Dir : Type} [Fintype Dir] (loc : J ↪ Site m × Dir)
    (keep : ∀ v, (record v).query ⊆ enlarged Ao Cp cut key old origin M b r X D v)
    (includes : ∀ v j, j ∈ (record v).guards → (loc j).1 ∈ (record v).query)
    (μ : ℝ)
    (delay : factor (Fintype.card χ) Kc ac R μ * (2*(b:ℝ)+1)^4 * Fintype.card Dir ≤ 1)

include o data assignment ha pr cap hs op sq mo om pc mc hw hc mi mr hi hr inside vanish
  keep includes delay in
theorem one_order (j i : ℕ) (z : Site m)
    (v : orders (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h)) :
    let E := enlarged Ao Cp cut key old origin M b r X D
    let Fv := fun p => selectedPayload G1 V1 β ratio score chart
      (fun y u => part blocked (record ∘ v.2) inner rare u
        (ordered Ao Cp cut key a v.2 u y) p)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    ENNReal.ofReal (testWeight Ao Cp cut key old origin M j b r z δ i X D v) *
      (∑ p, ENNReal.ofReal (Real.exp (μ*((fresh (record ∘ v.2) pre p).card:ℝ))) *
        ∑ y, ∫⁻ u, ENNReal.ofReal ‖ρ u * Fv p y u‖) ≤
      ENNReal.ofReal (wholePrice E z b (net Ao Cp cut key D w)
        (ConnectedGas.size Ao Cp cut key old r D) j (δ+1) i v) *
      integralPrice β Kc Dc ac R S k (embed coord pre) x (ownerProduct G1 β c t) := by
  intro E
  have hs' := div_nonneg hs (pow_nonneg pr.le 3)
  have hh := (pow_pos pr 3).trans_le cap
  have hfee := fee_nn Ao Cp cut key w hw hs' hh.le D v
  have hw' := testWeight_nn Ao Cp cut key (δ := δ) (a := r) old origin M j b z i X D v
  refine weighted_cost G1 V1 coord pre o data mo
    (fun y u => ordered Ao Cp cut key a v.2 u y)
    (ordered_measured Ao Cp cut key ha hh om pc a mc v.2) hfee
    (fee_outputs Ao Cp cut key assignment ha pr cap hs op sq w hw a hc v)
    blocked (record ∘ v.2) inner rare mi mr hi hr inside vanish μ hw' ?_
  have hread := one_unit b E v.2 record loc keep includes pre
    (show 0 ≤ factor (Fintype.card χ) Kc ac R μ from (Real.exp_pos _).le) delay
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hread hw') hfee).trans_eq
    (restore_fee Ao Cp cut key (δ := δ) (a := r) (X := X) old origin M j b z w i v)

end
end XuGap.Guarded
#print axioms XuGap.Guarded.one_order
