import XuGap.MeshLimit
import XuGap.SpectralCoordinates
import SelectedSector.HeatChain

/-! Use the compact meshes in position coordinates. One sequence
serves the entire test space. Cell weights depend only on the
original test and never on a Hilbert space or a state. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open Metric

def positionGrid (n : ℕ) : SimpleFunc Momentum FourMomentum :=
  ((Classical.choice (band_grid (Nat.cast_nonneg n))).q n).comp
    splitPosition splitPosition_continuous.measurable

theorem positionGrid.limit (x : Momentum) :
    Tendsto (fun n => jointVector (positionGrid n x)) atTop (𝓝 x) := by
  have h : Tendsto (fun n => positionGrid n x) atTop (𝓝 (splitPosition x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      ‖splitPosition x‖)] with n hn
    rw [dist_comm]
    exact (Classical.choice (band_grid (Nat.cast_nonneg n))).dist_le _ _
      (by rwa [Metric.mem_closedBall,dist_zero_right])
  simpa only [Function.comp_def,joint_split] using
    (jointVector.continuous.tendsto _).comp h

def cellTest (n : ℕ) (p : FourMomentum) (f : SpaceTest) : Momentum → ℂ :=
  ((positionGrid n) ⁻¹' {p}).indicator f

def cellWeight (n : ℕ) (p : FourMomentum) (f : SpaceTest) : ℂ :=
  ∫ x, cellTest n p f x

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cell_formula (n : ℕ) (f : SpaceTest) (F : FourMomentum → H) :
    (∫ x, f x • F (positionGrid n x)) =
      ∑ p ∈ (positionGrid n).range, cellWeight n p f • F p := by
  classical
  have eq (x : Momentum) : f x • F (positionGrid n x) =
      ∑ p ∈ (positionGrid n).range, cellTest n p f x • F p := by
    rw [Finset.sum_eq_single (positionGrid n x)]
    · simp [cellTest]
    · intro p _ hp
      simp [cellTest,hp.symm]
    · intro h
      exact (h (SimpleFunc.mem_range.mpr ⟨x,rfl⟩)).elim
  have hi (p : FourMomentum) (_ : p ∈ (positionGrid n).range) :
      Integrable (fun x => cellTest n p f x • F p) :=
    (f.integrable.indicator ((positionGrid n).measurableSet_fiber p)).smul_const _
  simp_rw [eq]
  rw [integral_finset_sum _ hi]
  exact Finset.sum_congr rfl fun _ _ => integral_smul_const _ _

#print axioms XuGap.SelectedSector.positionGrid
#print axioms XuGap.SelectedSector.positionGrid.limit
#print axioms XuGap.SelectedSector.cellTest
#print axioms XuGap.SelectedSector.cellWeight
#print axioms XuGap.SelectedSector.cell_formula
end XuGap.SelectedSector
