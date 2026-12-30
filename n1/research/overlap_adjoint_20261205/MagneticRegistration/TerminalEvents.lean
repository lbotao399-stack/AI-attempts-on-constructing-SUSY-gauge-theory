import HistoryTransport

/-!
# Signed terminal event correction and exact recovery of the uncut microscopic column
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

variable (z : HistoryBonds t) (p : PatchTest (t.side t.depth)) (f : StepDensities t)

variable {S : MagneticScales} {b : Micro S} {y : Column b} {eq : t.side 0 = b.side}

def HistoryBonds.correction (z : HistoryBonds t) (f : StepDensities t)
    (side : t.side t.depth = m) (E : Set (Config m)) (hE : MeasurableSet E) :=
  z.loss ((PatchTest.onSet E hE).onGrid side) f

theorem HistoryBonds.recover (a : f.starts y eq) (side : t.side t.depth = m)
    (E : Set (Config m)) (hE : MeasurableSet E) :
    (∫ V in E, f.lastValue side V ∂linkMeasure m) - z.correction f side E hE ≤ y.compensated := by
  have c := (z.ceiling ((PatchTest.onSet E hE).onGrid side) f
    (StepDensities.initial a).1).trans_eq (StepDensities.initial a).2
  rw [PatchTest.read_grid,PatchTest.set_read] at c
  exact c

def PatchTest.full (n : ℕ) : PatchTest n :=
  ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem Bond.back_full (w : Bond n m) :
    w.back (PatchTest.full m) = PatchTest.full n := by
  have h : (w.back (PatchTest.full m)).f = (PatchTest.full n).f := by
    ext U
    simp [Bond.back,PatchTest.full,w.unit]
  cases r : w.back (PatchTest.full m)
  rw [r] at h
  congr 1

theorem HistoryBonds.tail_full (i : ℕ) (h : i ≤ t.depth) :
    z.tail (PatchTest.full _) i h = PatchTest.full _ := by
  induction h using Nat.decreasingInduction with
  | self => exact z.tail_last _
  | of_succ i v ih =>
    rw [z.tail_step _ i v,ih,Bond.back_full]

theorem HistoryBonds.uncut (a : f.starts y eq) (side : t.side t.depth = m) :
    (∫ V, f.lastValue side V ∂linkMeasure m) - z.loss (PatchTest.full _) f = y.compensated := by
  have c := z.account (PatchTest.full _) f
  rw [z.tail_full] at c
  simp only [PatchTest.read,PatchTest.full,one_mul] at c
  unfold StepDensities.lastValue
  rw [changeGrid_int,sub_eq_iff_eq_add,← (StepDensities.initial a).2]
  exact c

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.HistoryBonds.recover
#print axioms XuGap.MagneticGrid.Bond.back_full
#print axioms XuGap.MagneticGrid.HistoryBonds.tail_full
#print axioms XuGap.MagneticGrid.HistoryBonds.uncut
