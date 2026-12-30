import SignedRows.SignedFamily
import SignedRows.InfiniteInputs

/-! One simultaneous bound for the original complex density, all input words and every exterior coefficient. The equality of integrals is a HasSum in the original complex space. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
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
local instance integratedRowsSeedDecidableEq (sites : Seed → Finset Y) (r : ℝ) :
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
    [DecidableEq J] [LinearOrder (SignedSlot g)] {s q h : ℝ}
    {V : Transfer chart f g J} {D : chart → Matrix (f ⊕ g) J ℂ}
    {Pplus J₀ Pminus P₁ : chart → Matrix f f ℂ}
    {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ ActualSlots f) (a : chart → I → ℂ)

include o data in
theorem integrated_rows (inv : Resolves V.projection V.compressed D)
    (rows : wordRows V D Pplus J₀ Pminus P₁ s q) (hh : 0 < h)
    (hB : 0 ≤ B₀) (price : ∀ u (v : Finset I), ∑ i ∈ v, ‖a u i‖ *
      (Real.sqrt ((1+q^2)*(1+(h*s)^2))/h)^(n i) ≤ B₀)
    [Countable I] (mo : MeasuredOwners V1 chart ratio score) (mv : V.Measured)
    (mi : MeasuredInput Pplus J₀ Pminus P₁) (ma : ∀ i, Measurable (fun u => a u i)) :
    let F := fun i => selectedPayload G1 V1 β ratio score chart
      (fun y u => a u i * V.word D Pplus J₀ Pminus P₁ (key i) h u y)
    let G := selectedPayload G1 V1 β ratio score chart
      (fun y u => V.family D Pplus J₀ Pminus P₁ key h a u y)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let L := integralPrice β Kc Dc ac R S k e x (ownerProduct G1 β c t * B₀)
    (∀ u y, Summable (fun i => a u i * V.word D Pplus J₀ Pminus P₁ (key i) h u y)) ∧
    (∑' i, ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * F i y z‖) ≤ L ∧
    (∀ i y, Integrable (fun z => ρ z * F i y z)) ∧
    (∀ y, HasSum (fun i => ∫ z, ρ z * F i y z) (∫ z, ρ z * G y z)) ∧
    (∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * G y z‖) ≤ L ∧
    (∀ y, Integrable (fun z => ρ z * G y z)) ∧
    ENNReal.ofReal (∑ y, ‖∫ z, ρ z * G y z‖) ≤ L := by
  have hp (u : chart) (v : Finset I) :
      ∑ i ∈ v, ∑ y, ‖a u i * V.word D Pplus J₀ Pminus P₁ (key i) h u y‖ ≤ B₀ := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans (price u v)
    simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (rows.word hh (key i) u) (norm_nonneg _)
  have ht (u : chart) := rows.family key hh u (price u)
  obtain ⟨bnd,term,hs⟩ := infinite_inputs G1 V1 o data
    (fun i y u => a u i * V.word D Pplus J₀ Pminus P₁ (key i) h u y)
    hB hp mo (fun i y => (ma i).mul (mv.word h inv mi (key i) y))
  exact ⟨fun u => (ht u).1,bnd,term,hs,
    o.integrate G1 V1 data _ hB (fun u => (ht u).2)
      (mo.payload G1 V1 β _ (mv.family key h inv mi ma))⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.integrated_rows
