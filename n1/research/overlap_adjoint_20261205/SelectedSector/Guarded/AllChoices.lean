import Guarded.Unsplit
import Guarded.Events
import ConnectedGas.Selected

/-! The complete series with every guard choice integrates to the signed unsplit series. This requires the value budget only and keeps the empty order. -/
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
local instance choiceWordSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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

include o data ha pr cap hs hb cl op p sq mo om pc mc mi mr hi hr inside in
omit [DecidableEq J] in
theorem all_choices [Countable I]
    (pay : anchorPay root old a r (widthCost s q 1 Bp/W^3) η n) :
    let guardsByWord := fun v : series (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h) =>
      record ∘ v.2
    let Fv := fun v : choices guardsByWord => selectedPayload G1 V1 β ratio score chart
      (fun y u => part blocked (guardsByWord v.1) inner rare u
        (ordered Ao Cp cut key a v.1.2 u y) v.2)
    let Gv := selectedPayload G1 V1 β ratio score chart
      (fun y u => ∑' v : series (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
        ordered Ao Cp cut key a v.2 u y)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    (∀ v y, Integrable (fun u => ρ u * Fv v y u)) ∧
    (∀ y, HasSum (fun v => ∫ u, ρ u * Fv v y u) (∫ u, ρ u * Gv y u)) := by
  letI : Countable (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h) :=
    roster_countable Ao Cp cut key ha pr cap hs op p q
  let f := fun v : series (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h) =>
    fun y u => ordered Ao Cp cut key a v.2 u y
  have meas : ∀ v y, Measurable (f v y) := fun v y =>
    ordered_measured Ao Cp cut key ha ((pow_pos pr 3).trans_le cap) om pc a mc v.2 y
  have budget := full_price root old a (width_nn pr hs hb q) pay
  exact (unsplit G1 V1 o data mo f meas (Real.exp_pos _).le
    (fun u => finite_volume Ao Cp cut key ha pr cap hs hb cl op p sq a u (budget u))
    blocked (fun v => record ∘ v.2) inner rare mi mr hi hr inside).2

end
end XuGap.Guarded
#print axioms XuGap.Guarded.all_choices
