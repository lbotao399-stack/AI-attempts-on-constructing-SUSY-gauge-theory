import SelectedSector.PositionAverage
import SelectedSector.LaplaceTransport

/-! At fixed heat regularization, first pass to real time on
a fixed finite mesh. Next refine the mesh. The induction uses
strong convergence on varying inputs at both steps. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S)

def meshChain (h n : ℕ) (u : H) : List (Insert ι) → H
  | [] => u
  | a :: l => ∑ p ∈ (positionGrid n).range, cellWeight n p a.f •
      S.transport (jointVector p) ((M a.i).matrix (originalWordHeatTime851 h))
        (meshChain h n u l)

def laplaceChain (h n j : ℕ) (u : H) : List (Insert ι) → H
  | [] => u
  | a :: l => ∑ p ∈ (positionGrid n).range, cellWeight n p a.f •
      laplaceTransport S p ((M a.i).matrix (originalWordHeatTime851 h)) j
        (laplaceChain h n j u l)

theorem laplaceChain.limit (h n : ℕ) (u : H) (l : List (Insert ι)) :
    Tendsto (fun j => laplaceChain M h n j u l) atTop (𝓝 (meshChain M h n u l)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons a l ih =>
    simp only [laplaceChain,meshChain]
    exact tendsto_finset_sum _ fun p _ =>
      (laplace_transport_limit S p _ ih).const_smul _

variable [CompleteSpace H]

theorem meshChain.limit (h : ℕ) (u : H) (l : List (Insert ι)) :
    Tendsto (fun n => meshChain M h n u l) atTop
      (𝓝 (heatChain M (fun _ => h) u l)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons a l ih =>
    simp only [meshChain,heatChain]
    exact grid_limit _ _ _ ih

#print axioms XuGap.SelectedSector.meshChain
#print axioms XuGap.SelectedSector.laplaceChain
#print axioms XuGap.SelectedSector.laplaceChain.limit
#print axioms XuGap.SelectedSector.meshChain.limit
end XuGap.SelectedSector
