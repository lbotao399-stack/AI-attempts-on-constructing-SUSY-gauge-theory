import PatchAdjoint

/-!
# The same sequence of physical link kernels at every age of the fitted history
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped BigOperators
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
variable {n m : ℕ}
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

variable {t : PrimaryHistory}

structure HistoryBonds (t : PrimaryHistory) where
  bond : ∀ i, i < t.depth → Bond (t.side i) (t.side (i+1))

variable (z : HistoryBonds t)

def HistoryBonds.tail (z : HistoryBonds t) (p : PatchTest (t.side t.depth))
    (i : ℕ) (h : i ≤ t.depth) : PatchTest (t.side i) :=
  if q : i < t.depth then
    (z.bond i q).back (z.tail p (i+1) q)
  else
    (show t.depth = i by omega) ▸ p
termination_by t.depth-i
decreasing_by omega

theorem HistoryBonds.tail_last (p : PatchTest (t.side t.depth)) :
    z.tail p t.depth le_rfl = p := by
  rw [tail,dif_neg (Nat.lt_irrefl _)]

theorem HistoryBonds.tail_step (p : PatchTest (t.side t.depth)) (i : ℕ) (h : i < t.depth) :
    z.tail p i h.le = (z.bond i h).back (z.tail p (i+1) h) := by
  rw [tail,dif_pos h]

structure StepDensities (t : PrimaryHistory) where
  value : ∀ i, i ≤ t.depth → Config (t.side i) → ℝ
  meas : ∀ i v, Measurable (value i v)
  int : ∀ i v, Integrable (value i v) (linkMeasure (t.side i))

def HistoryBonds.defect (z : HistoryBonds t) (p : PatchTest (t.side t.depth))
    (f : StepDensities t) (i : ℕ) :=
  if h : i < t.depth then (z.tail p (i+1) h).read
    (fun V => f.value (i+1) h V - (z.bond i h).out (f.value i h.le) V)
  else 0

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.HistoryBonds.tail_last
#print axioms XuGap.MagneticGrid.HistoryBonds.tail_step
