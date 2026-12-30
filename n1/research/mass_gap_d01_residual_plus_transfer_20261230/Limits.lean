import MassLift.Combined
import MassLift.UnitBounds
import LatticeDag.PeriodicAlgebra
import XuGap.CommonStatement

/-! PeriodicLimits follows from the existing bound leaves, even without the energy condition. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open XuGap.CommonOS
open LatticeGap.Xi (Auxiliary SepA SepP tests IterLim corrA)
variable {P : Programme} {X : Auxiliary P} {k : ℕ}

theorem separate_ordinary {tr : Trajectory} (R : Renormalization tr) :
    Separate (wordArray (corrA R)) := by
  have e : wordArray (corrA R) = correlations R := by
    funext i N m V f
    exact LatticeDag.Xi.corrA_ofFn R i N V f
  rw [e]
  exact separate_corr R

theorem separate_torus (X : Auxiliary P) : Separate (wordArray X.corr) :=
  separate_word _ (LatticeDag.Periodic.corr_label X) (LatticeDag.Periodic.corr_test X)

theorem common_limits {D : Notes P.tr} {z : ℕ → ℕ → Label → Test → ℂ}
    (a : BoundsSplit.Leaves P.R z D) (b : LatticeDag.Xi.PeriodicBound X)
    (s : Selection P.R) :
    ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧ LatticeDag.Xi.Converges X s q e := by
  obtain ⟨B,hb,hB⟩ := label_span
  exact combined hb hB a.conventions.span (unit_bounds a) b
    (separate_ordinary P.R) (separate_torus X) s

theorem periodicLimits {D : Notes P.tr} {z : ℕ → ℕ → Label → Test → ℂ}
    (a : BoundsSplit.Leaves P.R z D) (b : LatticeDag.Xi.PeriodicBound X) :
    LatticeDag.Xi.PeriodicLimits X :=
  fun s _ => common_limits a b s

#print axioms MassLift.separate_ordinary
#print axioms MassLift.separate_torus
#print axioms MassLift.common_limits
#print axioms MassLift.periodicLimits

end MassLift
end
