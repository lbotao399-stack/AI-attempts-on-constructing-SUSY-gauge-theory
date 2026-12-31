import InteriorJets.Evaluation
import Guarded.Supported

/-! The integrable dominating function uses the same selected law with scalar observable one. Its density and the owner values are held fixed. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open GroupedPaths Guarded
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr J : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype χ]
local instance jetDomSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : J × χ ↪ ι) (old : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord old) d x ratio score chart)

open Filter Topology
variable (mo : MeasuredOwners V1 chart ratio score)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (f : chart → E → ℂ) (df : ∀ z, ContDiff ℝ N (f z))
    (mf : ∀ u, Measurable (fun z => f z u))

def selected (β : ℂ) (Q : Matrix ι ι ℝ) (ratio : γ → (ι → ℝ) → ℂ) (score : (ι → ℝ) → ℂ)
    (chart : Set (ι → ℝ)) (h : chart → ℂ) (z : ι → ℝ) :=
  MagneticGrid.originalJoinedDensity944 Q β z *
    selectedPayload G1 V1 β ratio score chart (fun _ : Unit => h) () z

include o data mo in
theorem scalar_integrable (h : chart → ℂ) (mh : Measurable h)
    (nn : 0 ≤ B₀) (bd : ∀ z, ‖h z‖ ≤ B₀) :
    Integrable (selected G1 V1 β Q ratio score chart h) := by
  have a := o.integrate G1 V1 data (fun _ : Unit => h) nn
    (fun z => by simpa using bd z)
    (mo.payload G1 V1 β _ (fun _ => mh))
  exact a.2.1 ()

omit [Fintype Y] in
theorem selected_value (h : chart → ℂ) {z : ι → ℝ} (hz : z ∈ chart) :
    selected G1 V1 β Q ratio score chart h z =
    selected G1 V1 β Q ratio score chart (fun _ => 1) z * h ⟨z,hz⟩ := by
  classical
  simp only [selected,selectedPayload,originalFullSelectedActualPayload851,GroupedPaths.clipped,
    dif_pos hz,mul_one]
  ring

omit [Fintype Y] in
theorem selected_zero (h : chart → ℂ) {z : ι → ℝ} (hz : z ∉ chart) :
    selected G1 V1 β Q ratio score chart h z = 0 := by
  classical
  simp [selected,selectedPayload,originalFullSelectedActualPayload851,GroupedPaths.clipped,hz]

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.selected
#print axioms XuGap.InteriorJets.scalar_integrable
#print axioms XuGap.InteriorJets.selected_value
#print axioms XuGap.InteriorJets.selected_zero
