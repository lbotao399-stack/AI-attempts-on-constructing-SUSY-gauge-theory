import EnergyClaim
import WardDag.Model

/-!
# The spectral measure of the original one-parameter subgroup
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open GoT.Ward
variable {T : Theory}

def marginal (M : Base T) (x : T.H) : Measure ℝ := (M.J.μ x).map Prod.fst

theorem split_time (t : ℝ) : splitPosition (EuclideanSpace.single 0 t) = (t,0) := by
  refine Prod.ext ?_ ?_
  · simp [splitPosition]
  · ext i
    change (EuclideanSpace.single (0:Fin 4) t) i.succ = (0:ℝ)
    simp [EuclideanSpace.single_apply, Fin.succ_ne_zero]

theorem represents (M : Base T) (x : T.H) : Law T x (marginal M x) := by
  haveI := M.J.finite x
  constructor
  · unfold marginal
    infer_instance
  intro t
  change _ = ∫ a, timePhase t a ∂marginal M x
  rw [← M.trans, split_time, JointSpectrum.U, M.J.measure (translationWave_bounded _),
    marginal,integral_map measurable_fst.aemeasurable (timePhase_cont _).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun p => by simp [translationWave,timePhase,mul_comm])

#print axioms GoT.Energy.marginal
#print axioms GoT.Energy.split_time
#print axioms GoT.Energy.represents
end GoT.Energy
