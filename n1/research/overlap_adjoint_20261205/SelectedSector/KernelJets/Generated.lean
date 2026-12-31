import KernelJets.Compulsory
import KernelJets.Marginal

/-! Multiply the normalized moving marginal, complete compulsory seed product and every ordered ratio. This split is an identity at every argument. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths Filter Topology WickJets
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal ContDiff
variable {Y Seed F B C K A H Fr De Tag Pr : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr] [DecidableEq C]
    {ι : Type} [Fintype ι] [DecidableEq ι]
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E} {N : ℕ}
    (V : E → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
    {D : ℝ}
variable (v : OwnerMotion G1 V N u β chart D) (hn : 1 ≤ N)
variable {γ : Type} [Fintype γ] (s : Selection γ ι N u)
    (o : RealizedOwners G1 (V u) β c t chart) (m : MeasuredOwners (V u) chart s.center (fun _ => 1))

open Guarded MagneticGrid
variable {J₀ : Type} [Fintype J₀] {Z : chart → E → ι → ℝ}
    {A₀ : E → Matrix ι ι ℝ} {j : chart → J₀ → E → ℝ}
    {g₀ D₀ B₀ R L c₀ H₀ C₀ : ℝ}
    (motion : Motion N u A₀ β Z j g₀ D₀ B₀ R L c₀ H₀ C₀) (dim : ℕ)

def generated (A₀ : E → Matrix ι ι ℝ) (β : ℂ) (Z : chart → E → ι → ℝ)
    (j : chart → J₀ → E → ℝ) (g₀ : ℝ) (dim : ℕ) (z : chart) (w : E) :=
  change A₀ u β Z j g₀ dim z w * mandatory G1 (V w) β z.val *
    ratios Z s.endpoints s.coefficient z w

include v hn o m motion in
theorem generated_price :
    Variation N u (jacRate (Fintype.card J₀) N c₀ H₀ C₀ + rate (Fintype.card ι) N β D₀ B₀ L R +
        ownerRate G1 N D + s.rate R L)
      (fun z => ownerProduct G1 β c t * ∏ i, ratioPrice (count ∘ s.endpoints) s.x i z.val)
      (generated G1 V s A₀ β Z j g₀ dim) := by
  have cv := compulsory G1 V v hn o m motion.realPart
  have r := (motion.variation dim hn).mul cv
  simp only [one_mul] at r
  exact r.mul (Selection.variation motion s hn)

omit [Fintype Y] in
include motion in
theorem original_held (z : chart) (w : E) :
    originalJoinedDensity944 (A₀ u)⁻¹ β z.val * generated G1 V s A₀ β Z j g₀ dim z w =
      (↑(g₀^dim * ∏ i, j z i u : ℝ) : ℂ) * held A₀ β (Z z) (j z) g₀ dim w *
        mandatory G1 (V w) β z.val * ratios Z s.endpoints s.coefficient z w := by
  rw [generated,← mul_assoc,← mul_assoc,motion.recover]

omit [Fintype Y] in
include motion in
theorem original_center (z : chart) :
    generated G1 V s A₀ β Z j g₀ dim z u =
      mandatory G1 (V u) β z.val * ∏ i, s.center i z.val := by
  simp only [generated,change,div_self (motion.nz dim z u),one_mul,ratios,
    motion.center,Selection.center]

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.generated
#print axioms XuGap.KernelJets.generated_price
#print axioms XuGap.KernelJets.original_held
#print axioms XuGap.KernelJets.original_center
