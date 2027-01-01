import SeaFour.Rank

/-! Nonnegative continuous polynomial-root reserve for the common vacuum. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
def held (U : Config n) (c d : ℝ) : Finset (Slot n) :=
  if h : ∃ S, Withdraw U c d S then h.choose else ∅

def remainderSet (U : Config n) (c d : ℝ) := Finset.univ \ held U c d

def reserve (U : Config n) (c d m : ℝ) :=
  Real.sqrt (Real.sqrt (∏ i ∈ remainderSet U c d, level (energyEigen U i) m))

theorem reserve_nonneg (U : Config n) (c d m : ℝ) :
    0 ≤ reserve U c d m := Real.sqrt_nonneg _

theorem reserve_cont (U : Config n) (c d : ℝ) : Continuous (reserve U c d) := by
  unfold reserve level
  apply Continuous.sqrt
  apply Continuous.sqrt
  exact continuous_finset_prod _ (fun _ _ => by fun_prop)

include a in
theorem reserve_mono (hx : 0 ≤ x) (h : x ≤ y) :
    reserve U c d x ≤ reserve U c d y := by
  unfold reserve
  exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (partial_ratio _ (energy_range U a) _ hx h))

include a in
theorem reserve_pow (m : ℝ) :
    reserve U c d m ^ 4 = ∏ i ∈ remainderSet U c d, level (energyEigen U i) m := by
  unfold reserve
  rw [show 4 = 2 * 2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (Finset.prod_nonneg (fun i _ =>
      level_nn (energy_range U a i).1 (energy_range U a i).2 m))]

include a hc hd in
theorem factorization (ok : Available U c d) (m : ℝ) :
    (vacuum U m).re ^ 4 = reserve U c d m ^ 4 *
      (SeaRows.cost m c ^ 2 * SeaRows.cost m d ^ 2) := by
  have e : Withdraw U c d (held U c d) := by
    have h := withdrawable a hc hd ok
    rw [held,dif_pos h]
    exact h.choose_spec
  rw [all_masses U a, reserve_pow a,← e m]
  exact (Finset.prod_sdiff (Finset.subset_univ _)).symm

#print axioms XuGap.SeaFour.held
#print axioms XuGap.SeaFour.remainderSet
#print axioms XuGap.SeaFour.reserve
#print axioms XuGap.SeaFour.reserve_nonneg
#print axioms XuGap.SeaFour.reserve_cont
#print axioms XuGap.SeaFour.reserve_mono
#print axioms XuGap.SeaFour.reserve_pow
#print axioms XuGap.SeaFour.factorization

end XuGap.SeaFour
