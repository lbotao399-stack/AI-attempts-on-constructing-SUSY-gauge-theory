import SelectedSector.LaplaceSums
import XuGap.SpectralCells
import XuGap.FourGenerators
import XuGap.BandSlope

/-! A bounded approximation of the unitary group by finite sums
of positive-time contractions. Only the forward cone enters the
identification of the limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

def euclideanStep (k : ℕ) := S.read (originalWordHeatSymbol851 k)

def laplaceMove (t : ℝ) (n : ℕ) := S.read (laplaceSymbol ((laplace t).a n))

theorem laplace_read (a : ℕ →₀ ℂ) : BoundedSymbol (laplaceSymbol a) ∧
    S.read (laplaceSymbol a) = ∑ k ∈ a.support, (a k) • euclideanStep S k := by
  let f (k : ℕ) (p : FourMomentum) := a k * originalWordHeatSymbol851 k p
  have h := S.sum_read a.support f (fun k => BoundedSymbol.scale _
    (originalWordHeatBounded851 (by positivity : (0:ℝ) ≤ k)))
  have he : laplaceSymbol a = fun p => ∑ k ∈ a.support, f k p := by
    funext p
    simp only [laplaceSymbol,Finsupp.linearCombination_apply,Finsupp.sum,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f]
  rw [he,h.2]
  exact ⟨h.1,Finset.sum_congr rfl fun k _ => S.scale _
    (originalWordHeatBounded851 (by positivity : (0:ℝ) ≤ k))⟩

theorem laplace_cost (t : ℝ) (n : ℕ) : ‖laplaceMove S t n‖ ≤ 4 :=
  S.cost (laplace_read S _).1 4 ((laplace t).bound n)

theorem laplace_strong (t : ℝ) (v : H) :
    Tendsto (fun n => laplaceMove S t n v) atTop (𝓝 (S.move (t • axis 0) v)) := by
  let g (p : FourMomentum) := timePhase (max p.1 0) t
  have hg : BoundedSymbol g := by
    refine ⟨Continuous.measurable ?_,1,fun p => (timePhase_norm _ _).le⟩
    unfold g timePhase
    fun_prop
  have he : S.read g = S.move (t • axis 0) := by
    rw [JointSpectrum.move,axis_split]
    apply S.congr hg (translationWave_bounded _)
    intro p hp
    rw [axis_wave,component_zero]
    exact congrArg (fun z => timePhase z t) (max_eq_left ((norm_nonneg _).trans hp))
  rw [←he]
  apply S.strong _ _ (fun _ => (laplace_read S _).1) hg (K:=5) _ (laplace t).limit v
  intro i p
  exact (norm_sub_le _ _).trans (by unfold g; rw [timePhase_norm]; linarith [(laplace t).bound i p])

#print axioms XuGap.SelectedSector.euclideanStep
#print axioms XuGap.SelectedSector.laplaceMove
#print axioms XuGap.SelectedSector.laplace_read
#print axioms XuGap.SelectedSector.laplace_cost
#print axioms XuGap.SelectedSector.laplace_strong
end XuGap.SelectedSector
