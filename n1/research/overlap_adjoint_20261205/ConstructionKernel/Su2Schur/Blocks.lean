import Su2Schur.Resolvent
import Su2Schur.Physical

/-! The three kernels of the full output, on exactly the logarithm chart. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Network
open CliffordAlgebra
variable {n l : ℕ}


variable [NeZero n] {β m M : ℝ} {U : Config (n*3)} {d : Window}

def chartMean (Z : Links (n*3)) := ((Real.sqrt 3:ℝ):ℂ)⁻¹ • avg Z

def chartResponse (m : ℝ) (Z : Links (n*3)) :=
  covariance m Z * ((chartMean Z)ᵀ * precision n)

def chartReduced (m : ℝ) (Z : Links (n*3)) :=
  precision n - precision n * chartMean Z * chartResponse m Z

def meanCost (s : ℝ) := ‖((Real.sqrt 3:ℝ):ℂ)⁻¹‖ * (1 + avgFee s 3)
def precisionCost := ‖(3:ℂ)‖ * (12:ℝ)
def responseCost (s : ℝ) := covarianceCost s * (meanCost s * precisionCost)
def reducedCost (s : ℝ) := precisionCost + precisionCost * meanCost s * responseCost s

theorem physical_blocks (U : Config (n*3)) (m : ℝ) :
    covariance m (actual U) = (augmented (majoranaMatrix U m) (mean U))⁻¹ ∧
    chartResponse m (actual U) = response (majoranaMatrix U m) (mean U) ∧
    chartReduced m (actual U) = reduced (majoranaMatrix U m) (mean U) := by
  have h : chartMean (actual U) = mean U := by rw [chartMean,avg_actual]; rfl
  simp only [covariance,chartResponse,chartReduced,response,reduced,h,full_actual,
    augmented_physical,and_self]

theorem mean_rows (U : Config (n*3)) (hd : Room d M) :
    Network.Rows d Network.root point (fun u => chartMean (move U u)) (meanCost d.rate) ∧
    Network.Rows d point Network.root (fun u => (chartMean (move U u))ᵀ) (meanCost d.rate) := by
  obtain ⟨ha,hb⟩ := average_base d U
  obtain ⟨hf,hg⟩ := average_delta U hd.link hd.cell
  constructor
  · apply (((hf.mono hd.mean).add ha).scale ((Real.sqrt 3:ℝ):ℂ)⁻¹).congr
    intro u _
    rw [sub_add_cancel]
    rfl
  apply (((hg.mono hd.mean).add hb).scale ((Real.sqrt 3:ℝ):ℂ)⁻¹).congr
  intro u _
  rw [sub_add_cancel,chartMean,Matrix.transpose_smul]

theorem precision_rows (d : Window) :
    Network.Rows d Network.root Network.root (fun _ => precision n) precisionCost :=
  (charge_fiber d).scale (3:ℂ)

theorem block_rows (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hd : Room d M) :
    Network.Rows d point Network.root (fun u => chartResponse m (move U u)) (responseCost d.rate) ∧
    Network.Rows d Network.root Network.root (fun u => chartReduced m (move U u)) (reducedCost d.rate) := by
  obtain ⟨hl,hr⟩ := mean_rows U hd
  have hp := precision_rows (n:=n) d
  have hy := (covariance_rows h hm hM hd).mul (hr.mul hp)
  exact ⟨hy,hp.sub ((hp.mul hl).mul hy)⟩

end XuGap.Su2Construction.Schur
end
