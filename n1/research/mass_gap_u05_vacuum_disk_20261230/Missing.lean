import SeaDisk.TraceDeficit
import BoundaryWords.Resolution

/-! The lower bound persists throughout every active gauge configuration and every mass up to one. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
open TwistedVacuum ThermalWords BoundaryWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {μ ν : Fin 4} {x y : Site n}
open XuGap.OriginalMeasure LatticeGap MeasureTheory
variable {tr : Trajectory} {i N k : ℕ} {s : ℝ}
open scoped ComplexOrder

def uvScale (n : ℕ) := (2/199:ℝ) * Fintype.card (Slot n)

theorem deficit_sum (h : gaugeDensity β U ≠ 0) :
    ∑ i, (1-eigenSquare U i) = squareSum (1-overlap U) := by
  let a := (normalPos U).isHermitian
  have t : normalSquare U = spec a.eigenvectorUnitary.val (eigenSquare U) :=
    a.spectral_theorem
  rw [squareSum,eq_sub_iff_add_eq'.mpr (physical_pair h),t,
    ← spec_one _ a.eigenvectorUnitary.property.2,← spec_sub,trace_spec,Complex.ofReal_re]
  rfl

theorem factor_le_one (hx : r ∈ Set.Icc (0:ℝ) 1) (b : m ≤ 1) (p : 0 ≤ m) :
    massFactor r m ≤ 1 := by
  simpa [massFactor] using increasing_mass hx p b

theorem occupied_floor (hx : r ∈ Set.Icc (0:ℝ) 1) (p : 0 < m) (b : m ≤ 1) :
    m^2*(1-r) ≤ occupied m r := by
  rw [BoundaryWords.occupied,le_div_iff₀ (factor_strict p hx)]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2))
    (factor_le_one hx b p.le)

theorem trace_floor (hn : EvenBox n) (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    m^2 * uvScale n ≤ massReading m U := by
  apply (mul_le_mul_of_nonneg_left (complement_floor hn h) (sq_nonneg m)).trans
  rw [← deficit_sum h,Finset.mul_sum,mass_spectrum h p b]
  exact Finset.sum_le_sum fun i _ => occupied_floor (eigen_window h i) p b

#print axioms SeaDisk.uvScale
#print axioms SeaDisk.deficit_sum
#print axioms SeaDisk.factor_le_one
#print axioms SeaDisk.occupied_floor
#print axioms SeaDisk.trace_floor

end SeaDisk
end
