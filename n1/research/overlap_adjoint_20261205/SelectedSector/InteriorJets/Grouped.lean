import InteriorJets.OneFiber
import Guarded.SubsetSum

/-! Sum the selected signed arrays over distinct fresh edge sets. The Gaussian loss comes from the original fourth root, independent of derivative placement. -/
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
local instance jetGroupSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
theorem grouped_estimate (μ : ℝ) :
    let Fv := fun p => selectedPayload G1 V1 β ratio score chart (f p)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let q := factor (Fintype.card χ) Kc ac R μ
    (∑ p, ENNReal.ofReal (Real.exp (μ*((fresh g old p).card:ℝ))) *
      ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * Fv p y z‖) ≤
      ENNReal.ofReal (Real.exp (q * (guards g \ old).card)) *
        integralPrice β Kc Dc ac R S k (embed coord old) x (ownerProduct G1 β c t * B₀) := by
  intro Fv ρ q
  have hn : 0 ≤ q := (Real.exp_pos _).le
  refine grouped_price hn g old μ _ _ fun U sep => ?_
  have e := one_fiber G1 V1 coord old U o data mo g f mf nn bd ev
  exact (mul_le_mul_right e _).trans_eq (marked_price coord old U β Kc Dc ac R S k x
    (ownerProduct G1 β c t * B₀) μ sep)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.grouped_estimate
