import HistoryBonds

/-!
# Exact signed comparison using the terminal event propagated back to each step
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

theorem HistoryBonds.difference (i : ℕ) (h : i < t.depth) :
    z.defect p f i = (z.tail p (i+1) h).read (f.value (i+1) h) -
      (z.tail p i h.le).read (f.value i h.le) := by
  rw [defect,dif_pos h,z.tail_step p i h,
    (z.bond i h).adjoint _ (f.meas i h.le) (f.int i h.le)]
  unfold PatchTest.read
  simp_rw [mul_sub]
  exact integral_sub ((z.tail p (i+1) h).integrable (f.int _ _))
    ((z.tail p (i+1) h).integrable (out_integrable _ (f.meas _ _) (f.int _ _)))

def HistoryBonds.loss (z : HistoryBonds t) (p : PatchTest (t.side t.depth))
    (f : StepDensities t) := ∑ i ∈ Finset.range t.depth, z.defect p f i

theorem HistoryBonds.account :
    p.read (f.value t.depth le_rfl) =
      (z.tail p 0 (Nat.zero_le _)).read (f.value 0 (Nat.zero_le _)) + z.loss p f := by
  have e (i : ℕ) (h : i ≤ t.depth) :
      (z.tail p i h).read (f.value i h) =
      (z.tail p 0 (Nat.zero_le _)).read (f.value 0 (Nat.zero_le _)) +
        ∑ j ∈ Finset.range i, z.defect p f j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ,z.difference p f i h,← add_assoc,←ih (Nat.le_of_succ_le h)]
      exact (add_sub_cancel _ _).symm
  simpa only [tail_last] using e t.depth le_rfl

theorem HistoryBonds.ceiling (q : ∀ U, 0 ≤ f.value 0 (Nat.zero_le _) U) :
    p.read (f.value t.depth le_rfl) - z.loss p f ≤
      ∫ U, f.value 0 (Nat.zero_le _) U ∂linkMeasure (t.side 0) := by
  rw [z.account p f,add_sub_cancel_right]
  exact (z.tail p 0 _).cap (f.int _ _) q

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.HistoryBonds.difference
#print axioms XuGap.MagneticGrid.HistoryBonds.account
#print axioms XuGap.MagneticGrid.HistoryBonds.ceiling
