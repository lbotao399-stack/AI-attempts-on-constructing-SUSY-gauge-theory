import RetainedPaths.OriginalTable
import SignedRows.InfiniteInputs
import SignedRows.WeightedInputs

/-! Integrate individual long paths and short signed classes before summing. Each term keeps the common charge of its two chains and residual length on the original joined density. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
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
local instance itemSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
variable {f g J I : Type} [Fintype f] [Fintype g] [Fintype J] [DecidableEq f]
    [LinearOrder (SignedSlot g)] {s q h δ W Bp : ℝ}
    {V : Transfer chart f g J} {D : chart → Matrix (f ⊕ g) J ℂ}
    {Pplus J₀ Pminus P₁ : chart → Matrix f f ℂ}
    {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ ActualSlots f) (a : chart → I → ℂ)

include o data in
theorem integrated_items {α : ℝ} (cut : ℕ) (L : physicalLayers α (s/W^3) q V D Pplus J₀ Pminus P₁)
    (ha : 0 ≤ α) (hc : 0 ≤ δ) (pr : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (p : L.paired.cap (Bp*W^2)) (hB : 0 ≤ B₀)
    (pay : ∀ u (v : Finset I), ∑ i ∈ v, ‖a u i‖ * (widthCost s q δ Bp / W^3)^(n i) ≤ B₀)
    [Countable I] (mo : MeasuredOwners V1 chart ratio score)
    (op : pathMeasurable L.opened) (pc : pathMeasurable L.paired)
    (ma : ∀ i, Measurable (fun u => a u i)) :
    let F := fun v : indices L.opened L.paired key cut h δ => selectedPayload G1 V1 β ratio score chart
      (item L.opened L.paired key cut a v)
    let G := selectedPayload G1 V1 β ratio score chart
      (fun y u => V.family D Pplus J₀ Pminus P₁ key h a u y)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    (∑' v, ∑ y, ∫⁻ z, ENNReal.ofReal (itemWeight L.opened L.paired key cut v * ‖ρ z * F v y z‖)) ≤
      integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀) ∧
    (∀ v y, Integrable (fun z => ρ z * F v y z)) ∧
    (∀ y, HasSum (fun v => ∫ z, ρ z * F v y z) (∫ z, ρ z * G y z)) := by
  letI : Countable (indices L.opened L.paired key cut h δ) :=
    indices_countable _ _ _ _ ha ((pow_pos pr 3).trans_le cap) hc (div_nonneg hs
      (pow_nonneg pr.le _)) L.op p L.sq
  let Bv := fun v : indices L.opened L.paired key cut h δ => item L.opened L.paired key cut a v
  have m : ∀ v y, Measurable (Bv v y) := item_measurable _ _ _ _ ha op pc ma
  obtain ⟨_,hi,hm⟩ := infinite_inputs G1 V1 o data Bv hB
    (items_plain _ _ _ _ ha hc pr cap hs hb cl L.op p L.sq pay) mo m
  have eq (y : Finset (SignedSlot g)) (u : chart) :
      (∑' v, Bv v y u) = V.family D Pplus J₀ Pminus P₁ key h a u y :=
    (original_table key cut L ha hc pr cap hs hb cl p pay u y).tsum_eq
  simp_rw [eq] at hm
  exact ⟨weighted_inputs G1 V1 o data Bv hB mo m (itemWeight L.opened L.paired key cut)
    (fun v => zero_le_one.trans (itemWeight_ge _ _ _ _ ha hc v))
    (items_bound _ _ _ _ ha hc pr cap hs hb cl L.op p L.sq pay),hi,hm⟩

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.integrated_items
