import KernelJets.Compulsory
import KernelJets.Affine

/-! Apply minus beta to the actual physical weight. The positive derivative estimate uses a single quadratic moment even at the highest marked order. -/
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
variable {P L : ℝ} (hd : 0 ≤ D) (weight : ∀ h, ‖G1.w h‖ ≤ 1)
    (phys : ∀ᶠ w in 𝓝 u, ∀ (z : chart) h,
      Physical N w D P (Real.sqrt (energy z.val)) (fun a => (V a).rows z.val h))
    (cur : ∀ᶠ w in 𝓝 u, ∀ (z : chart) h i, priced N w D (P*Real.sqrt (energy z.val))
      (fun a => (V a).cur z.val h i))
    (mean : ∀ᶠ w in 𝓝 u, ∀ (z : chart) h i, priced N w D (P*Real.sqrt (energy z.val))
      (fun a => (V a).mean z.val h i))

def rawRate (D P : ℝ) (β : ℂ) := (speed D+speed D)*(1+‖β‖*(10*capacity P^2))

omit [PseudoMetricSpace Y] [Fintype Y] [DecidableEq ι] [Fintype Seed] [Fintype A] [Fintype H]
  [Fintype De] [Fintype Tag] [Fintype Pr] in
include weight phys cur mean in
theorem physical_log (l : LiveEnergy (F := F) (B := B) (C := C) (K := K) G1.selected) (β : ℂ) :
    ∀ᶠ w in 𝓝 u, ∀ z : chart, priced N w (speed D+speed D)
      (‖β‖*(10*capacity P^2)*energy z.val) (energyLog G1 V β l z.val) := by
  filter_upwards [phys,cur,mean] with w h b a z
  have t := affine_cost G1.w G1.selected (M := fun q => (V q).rows z.val)
    (cur := fun q => (V q).cur z.val) (mean := fun q => (V q).mean z.val)
    weight (h z) (b z) (a z) l.val
  have q := (constant N w (-β)).mul (toComplex w t)
  rw [zero_add,norm_neg,Real.sq_sqrt (energy_pos _).le,← mul_assoc] at q
  exact q

variable {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (meas : ∀ w, MeasuredOwners (V w) chart rat score)

omit [PseudoMetricSpace Y] [Fintype Y] [DecidableEq ι] [Fintype Seed] [Fintype A] [Fintype H]
  [Fintype De] [Fintype Tag] [Fintype Pr] in
include hd weight phys cur mean meas in
theorem physical_exponent (l : LiveEnergy (F := F) (B := B) (C := C) (K := K) G1.selected) (β : ℂ) :
    Exponent N u (rawRate D P β) (fun z : chart => energyLog G1 V β l z.val) := by
  have h := physical_log G1 V weight phys cur mean l β
  have q := speed_nn hd
  refine ⟨by unfold rawRate; positivity,fun z => (h.self_of_nhds z).1,fun w => ?_,?_⟩
  · exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      ((meas w).energy G1 (V w) l.val))
  filter_upwards [h] with w hw z k hi le
  refine ((hw z).2 k le).trans ?_
  rw [rawRate,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (positive_power (by positivity) hi) (by positivity))
    (energy_pos _).le

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.rawRate
#print axioms XuGap.KernelJets.physical_log
#print axioms XuGap.KernelJets.physical_exponent
