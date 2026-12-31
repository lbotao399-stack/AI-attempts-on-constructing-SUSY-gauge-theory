import Guarded.Supported

/-! The absolute derivative budget on the entire selection family also holds on each fresh-event fiber. Keep the real support implication before narrowing the chart. -/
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
variable {Y Seed F B C K A H Fr De Tag Pr Out J : Type} [Fintype Out] [DecidableEq J]
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype χ]
local instance jetFiberSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : J × χ ↪ ι) (old U : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord old) d x ratio score chart)

variable (mo : MeasuredOwners V1 chart ratio score)
    {T : Type} {n : ℕ} (g : Fin n → Record T J)
    (f : picks g → Out → chart → ℂ)
    (mf : ∀ p y, Measurable (f p y)) (nn : 0 ≤ B₀)
    (bd : ∀ z, ∑ p, ∑ y, ‖f p y z‖ ≤ B₀)
    (ev : ∀ p y z, f p y z ≠ 0 → ∀ j ∈ edges g p, large coord R z.val j)

include o data mo mf nn bd ev in
theorem one_fiber :
    let Fv := fun p => selectedPayload G1 V1 β ratio score chart (f p)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    (∑ p ∈ fiber g old U, ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * Fv p y z‖) ≤
      integralPrice β Kc Dc ac R S k (embed coord (old ∪ U)) x (ownerProduct G1 β c t * B₀) := by
  intro Fv ρ
  let a := fiber g old U
  let h := fun (q : ↥a × Out) => f q.1.val q.2
  have price (z : chart) : ∑ q, ‖h q z‖ ≤ B₀ := by
    rw [Fintype.sum_prod_type]
    change ∑ i ∈ a.attach, ∑ y, ‖f i.val y z‖ ≤ B₀
    rw [Finset.sum_attach a (fun i => ∑ y, ‖f i y z‖)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (bd z)
  have support (q : ↥a × Out) (z : chart) (nz : h q z ≠ 0) : ∀ j ∈ U, large coord R z.val j := by
    have he : fresh g old q.1.val = U := (Finset.mem_filter.mp q.1.property).2
    rw [← he]
    exact fun j hj => ev q.1.val q.2 z nz j (Finset.mem_sdiff.mp hj).1
  have r := (supported G1 V1 coord old U o data mo h
    (fun q => mf q.1.val q.2) nn price support).1
  rw [Fintype.sum_prod_type] at r
  rw [← Finset.sum_attach a (fun i => ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * Fv i y z‖)]
  exact r

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.one_fiber
