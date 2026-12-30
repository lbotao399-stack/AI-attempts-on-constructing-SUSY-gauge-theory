import RealReference
import EnergyActive

/-!
# Calibration for any presentation of the positive threshold
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward Energy Physical
variable {T : Theory}

theorem class_ref (h : SYM T) (M : Model T) {e : ℝ} (p : 0 < e)
    (q : ∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ d ≤ e)) :
    ∀ s, MeasurableSet s → ((∀ x, marginal M.toBase x s = 0) ↔ ref e s = 0) := by
  have k := calibrated h
  have l := k.2.2.2.2.2.1
  have eq : e = threshold T := le_antisymm
    ((l e p).mp ((q e p).mpr le_rfl))
    ((q _ k.1).mp ((l _ k.1).mpr le_rfl))
  intro s m
  rw [eq,ref_null _ m]
  exact classification h M m

#print axioms GoT.Realization.class_ref
end GoT.Realization
