import Guarded.Supported

/-! Sum the absolute values of all branch choices in a physical event fiber before using the one selected Gaussian estimate. -/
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
local instance chargeSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
    (f : Out → chart → ℂ)
    (mf : ∀ y, Measurable (f y)) (nn : 0 ≤ B₀) (bd : ∀ z, ∑ y, ‖f y z‖ ≤ B₀)
variable {T : Type} (blocked : Seed → Finset T) {n : ℕ}
    (g : Fin n → Record T J) (inner rare : J → chart → ℝ)
    (mi : ∀ j, Measurable (inner j)) (mr : ∀ j, Measurable (rare j))
    (hi : ∀ j z, inner j z ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ j z, rare j z ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j z, rare j z ≠ 0 → inner j z = 1)
    (vanish : ∀ j (z : chart), ¬ large coord R z.val j → rare j z = 1)

include o data mo mf nn bd mi mr hi hr inside vanish in
theorem charge :
    let Fv := fun b => selectedPayload G1 V1 β ratio score chart
      (fun y z => part blocked g inner rare z (f y z) b)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    (∑ b ∈ fiber g old U, ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * Fv b y z‖) ≤
      integralPrice β Kc Dc ac R S k (embed coord (old ∪ U)) x (ownerProduct G1 β c t * B₀) := by
  intro Fv ρ
  let a := fiber g old U
  let F := fun (q : ↥a × Out) (z : chart) => part blocked g inner rare z (f q.2 z) q.1.val
  have m (q) : Measurable (F q) := part_measurable blocked g inner rare mi mr _ (mf q.2) _
  have price (z : chart) : ∑ q, ‖F q z‖ ≤ B₀ := by
    rw [Fintype.sum_prod_type]
    change ∑ i ∈ a.attach, ∑ y, ‖part blocked g inner rare z (f y z) i.val‖ ≤ B₀
    rw [Finset.sum_attach a (fun i => ∑ y, ‖part blocked g inner rare z (f y z) i‖),
      Finset.sum_comm]
    refine (Finset.sum_le_sum fun y _ => ?_).trans (bd z)
    rw [fiber_norm blocked g inner rare z (fun j => hi j z) (fun j => hr j z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (mass_unit blocked g inner rare z
      (fun j => hi j z) (fun j => hr j z) (fun j => inside j z) old U).2
  have ev (q : ↥a × Out) (z : chart) (nz : F q z ≠ 0) : ∀ j ∈ U, large coord R z.val j := by
    have hp : weight blocked g inner rare z q.1.val ≠ 0 := by
      intro h
      exact nz (by simp [F,part,h])
    have he : fresh g old q.1.val = U := (Finset.mem_filter.mp q.1.property).2
    rw [← he]
    exact fun j hj => simultaneous blocked g inner rare z (fun j => vanish j z) q.1.val hp j
      (Finset.mem_sdiff.mp hj).1
  have r := (supported G1 V1 coord old U o data mo F m nn price ev).1
  rw [Fintype.sum_prod_type] at r
  rw [← Finset.sum_attach a (fun i => ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * Fv i y z‖)]
  exact r

end
end XuGap.Guarded
#print axioms XuGap.Guarded.charge
