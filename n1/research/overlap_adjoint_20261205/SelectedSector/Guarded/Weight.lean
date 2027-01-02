import Guarded.GuardCost
import Guarded.SumPrice

/-! Apply a field-independent test to a signed array while retaining the fresh-event exponential inside the selected estimate. -/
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
local instance weightSeedEq (sites : Seed → Finset Y) (r : ℝ) :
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
theorem weighted_cost (μ : ℝ) {w P : ℝ} (hw : 0 ≤ w)
    (cost : w * Real.exp (factor (Fintype.card χ) Kc ac R μ * (guards g \ old).card) * B₀ ≤ P) :
    let Fv := fun b => selectedPayload G1 V1 β ratio score chart
      (fun y z => part blocked g inner rare z (f y z) b)
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    ENNReal.ofReal w * (∑ b, ENNReal.ofReal (Real.exp (μ*((fresh g old b).card:ℝ))) *
      ∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * Fv b y z‖) ≤
      ENNReal.ofReal P * integralPrice β Kc Dc ac R S k (embed coord old) x (ownerProduct G1 β c t) := by
  intro Fv ρ
  have e := guard_cost G1 V1 coord old o data mo f mf nn bd blocked g inner rare mi mr hi hr
    inside vanish μ
  refine (mul_le_mul_right e _).trans ?_
  rw [one_factor coord old β Kc Dc ac R S k x _ nn,← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul hw,← ENNReal.ofReal_mul (mul_nonneg hw (Real.exp_pos _).le)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal cost) _

end
end XuGap.Guarded
#print axioms XuGap.Guarded.weighted_cost
