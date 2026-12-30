import CanonicalBlocks.RawSum
import CanonicalBlocks.OriginalSites
import PhysicalKeys.Integral

/-! One selected integral of the original three-list coefficients. The regular and forced hypotheses concern the raw lists only, with all comparison costs paid before deletion. -/
namespace XuGap.CanonicalBlocks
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
local instance blocksSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
open OriginalActualThreeListArgumentMatrices948
variable {α s q W Bp δ h ηr ηf : ℝ} {N l m b r M : ℕ} [NeZero m] [NeZero l]
    {I f g Jn : Type} [Fintype f] [DecidableEq f] [Fintype g] [Fintype Jn]
    [LinearOrder (SignedSlot g)] [Countable I]
    (xs : I → Raw f (Site (l*m))) (num : Fin N ≃ ActualSlots f) (a : chart → I → ℂ)
    (origin : Index) (root : I → Site (l*m)) (old : I → Finset (Site (l*m))) (forced : I → Prop)
    {V : Transfer chart f g Jn} {H₀ : chart → Matrix (f ⊕ g) Jn ℂ}
    {Rplus J₀ Rminus P₁ : chart → Matrix f f ℂ}
    (L : physicalLayers α (s/W^3) q V H₀ Rplus J₀ Rminus P₁) (cut : ℕ)
    {U : chart → ActualFiniteSU2OverlapU01.Config (l*m)}
    (X : f → ActualFiniteSU2OverlapU01.Site (l*m))
    {Z : SignedSlot g → ActualFiniteSU2OverlapU01.Site (l*m)}

include o data in
theorem raw_integrated (ha : 0 ≤ α) (hc : 0 ≤ δ) (pr : 0 < W) (cap : W^3 ≤ h)
    (hs : 0 ≤ s) (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (p : L.paired.cap (Bp*W^2)) (hη : 0 ≤ ηr+ηf)
    (mo : MeasuredOwners V1 chart ratio score)
    (om : pathMeasurable L.opened) (pc : pathMeasurable L.paired)
    (mc : ∀ i, Measurable (fun u => a u i))
    (large : 2*δ*(tileCount M:ℝ) ≤ l) (pos : 0 < b) (fine : r ≤ 2*b)
    (base : ∀ i, root i ∈ old i)
    (ready : ∀ i, (xs i).valid (anchor ∘ X))
    (pre : ∀ i, located (anchor ∘ slotSite X) (xs i).incoming)
    (cover : ∀ i, ∀ v ∈ (xs i).fixed, v ⊆ old i)
    (regular : ∀ z u (v : Finset I), (∀ i ∈ v, ¬ forced i ∧ root i = u) →
      ∑ i ∈ v, rawPrice xs a old r h (widthCost s q 1 Bp/W^3) z i ≤ ηr)
    (flagged : ∀ z u (v : Finset I), (∀ i ∈ v, forced i ∧ u ∈ old i) →
      ∑ i ∈ v, rawPrice xs a old r h (widthCost s q 1 Bp/W^3) z i ≤ ηf) :
    let Ao := restrictOpen L.opened num.toEmbedding
    let Cp := restrictPair L.paired num.toEmbedding
    let X₀ := slotSite X ∘ num
    ∀ D, assigned Ao Cp cut U X₀ Z r D →
    let I₀ := PhysicalKeys.roster Ao Cp cut (keys xs num) (s/W^3) q h
    let Fv := fun v : I₀ =>
      selectedPayload G1 V1 β ratio score chart
        (payload Ao Cp cut (keys xs num) (coefficient xs a h) v)
    let Gv := selectedPayload G1 V1 β ratio score chart
      (fun y u => ∑' i, a u i * (xs i).source V H₀ Rplus J₀ Rminus P₁ h u y)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    Countable I₀ ∧ (∀ v y, Integrable (fun u => ρ u * Fv v y u)) ∧
    (∀ y, HasSum (fun v => ∫ u, ρ u * Fv v y u) (∫ u, ρ u * Gv y u)) ∧
    ∀ (j : ℕ) (z : Site m),
    (∑' v : I₀, ∑ y, ∫⁻ u, ENNReal.ofReal
      ((hit Ao Cp cut (keys xs num) (old ∘ Sigma.fst) origin M j b r z δ X₀ D v *
        residual Ao Cp cut (keys xs num) v) * ‖ρ u * Fv v y u‖)) ≤
      integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * hitCost l b M j δ (ηr+ηf)) := by
  intro Ao Cp X₀ D geo I₀ Fv Gv ρ
  have op : Ao.cap (s/W^3) := fun i => L.op (num i)
  have pair := restrict_cap L.paired num.toEmbedding p
  have sq := restrict_square L.paired num.toEmbedding L.sq
  have pay := two_budgets xs a root old (anchor ∘ X) ready ((pow_pos pr 3).trans_le cap).le
    (width_nn pr hs hb q) forced base regular flagged
  refine ⟨roster_countable Ao Cp cut (keys xs num) ha pr cap hs op pair q,?_⟩
  have est := PhysicalKeys.integral G1 V1 o data Ao Cp cut (keys xs num) (coefficient xs a h)
    origin (root ∘ Sigma.fst) (old ∘ Sigma.fst) geo ha hc pr cap hs hb cl op pair sq hη mo
    (fun i j => om (num i) j) (fun i j => pc (num i) (num j))
    (coefficient_measurable xs a h mc) large pos fine (fun t => base t.1)
    (keys_at xs num old X ready pre cover) pay
  have eq (y : Finset (SignedSlot g)) (u : chart) :
      (∑' i, coefficient xs a h u i * wordRead (Ao.read u) (Cp.read u) (keys xs num i) h y) =
        ∑' i, a u i * (xs i).source V H₀ Rplus J₀ Rminus P₁ h u y :=
    (original_sum xs num a root old (anchor ∘ X) ready L cut ha pr cap hs hb cl p pay u y).2.tsum_eq.symm
  dsimp only at est
  simp_rw [eq] at est
  exact est

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.raw_integrated
