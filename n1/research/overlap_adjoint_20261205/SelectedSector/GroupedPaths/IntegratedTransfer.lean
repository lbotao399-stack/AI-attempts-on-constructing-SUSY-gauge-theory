import GroupedPaths.MeasuredClip

/-! A single selected physical component of (12.9) with all exterior outputs and a summable input family. The actual two-sided inverse and end estimates are derived on the selected chart. The owner and covariance tests remain explicit. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr Out : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C] [Fintype Out]
    {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance (sites : Seed → Finset Y) (r : ℝ) :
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

open OriginalActualThreeListArgumentMatrices948
variable {f g J I : Type} [Fintype f] [Fintype g] [Fintype J] [DecidableEq f] [DecidableEq g]
    [DecidableEq J] [LinearOrder (SignedSlot g)] {α t₀ δ e₀ r rp rm sj p w K₀ z D₀ : ℝ}
    {V : Transfer chart f g J} {P₀ : chart → Matrix (f ⊕ g) (f ⊕ g) ℂ}
    {R₀ A₀ : chart → Matrix J (f ⊕ g) ℂ} {D : chart → Matrix (f ⊕ g) J ℂ}
    {AF₀ : chart → Matrix J f ℂ} {AG₀ : chart → Matrix J g ℂ}
    {WF : chart → Matrix (f ⊕ g) f ℂ} {WG : chart → Matrix (f ⊕ g) g ℂ}
    {Pplus J₀ Pminus P₁ : chart → Matrix f f ℂ}
    {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ ActualSlots f) (a : chart → I → ℂ)

include o data in
theorem integrated_transfer
    (comp : CompressionData α t₀ δ V P₀ R₀ A₀ D)
    (fine : ColumnData α t₀ δ P₀ A₀ V.AF AF₀ WF) (coarse : ColumnData α t₀ δ P₀ A₀ V.AG AG₀ WG)
    (particle : Directional α (fun u => (WF u).toRows₂) r e₀)
    (hole : Directional α (fun u => (WG u).toRows₁) e₀ r)
    (eq : ∀ u, (WG u).toRows₂ = (P₀ u).toBlocks₂₂)
    (incoming : IncomingData α rp rm sj p Pplus J₀ Pminus P₁)
    (ht : SmallChart t₀ δ) (ha : 0 ≤ α) (he : 0 ≤ e₀)
    (hz : 1 ≤ z) (hk : 1 ≤ K₀) (scale : t₀ = K₀*z^2)
    (hd : 0 ≤ D₀) (fee : e₀ ≤ D₀/z^3) (hw : 0 < w)
    (pay : 3 * max (rp*sj+rm) (max p 1) * (max (rp*sj) rm+p+1) * K₀^5 * (z^2)^8 ≤ w^2)
    (hB : 0 ≤ B₀)
    (price : ∀ u (v : Finset I), ∑ i ∈ v, ‖a u i‖ *
      ((max (rp*sj+rm) (max p 1)*(D₀+1)+1)/z^3)^(n i) ≤ B₀)
    [Countable I] (mo : MeasuredOwners V1 chart ratio score) (mv : V.Measured)
    (mi : MeasuredInput Pplus J₀ Pminus P₁) (ma : ∀ i, Measurable (fun u => a u i)) :
    ∃ C', Resolves V.projection V.compressed C' ∧ EndBounds α t₀ δ e₀ r V C' ∧
    (∀ u y, Summable (fun i => a u i * V.word C' Pplus J₀ Pminus P₁ (key i) w u y)) ∧
    let f := selectedPayload G1 V1 β ratio score chart
      (fun y u => V.family C' Pplus J₀ Pminus P₁ key w a u y)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let L := integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀)
    (∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * f y z‖) ≤ L ∧
    (∀ y, Integrable (fun z => ρ z * f y z)) ∧
    ENNReal.ofReal (∑ y, ‖∫ z, ρ z * f y z‖) ≤ L := by
  obtain ⟨C',inv,_,ends⟩ := comp.end_bounds ht ha fine coarse particle hole eq
  have h (u : chart) := ends.width key ht ha he incoming hz hk scale hd fee hw pay a u (price u)
  exact ⟨C', inv, ends, fun u => (h u).1,
    o.integrate G1 V1 data _ hB (fun u => (h u).2)
      (mo.payload G1 V1 β _ (mv.family key w inv mi ma))⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.integrated_transfer
