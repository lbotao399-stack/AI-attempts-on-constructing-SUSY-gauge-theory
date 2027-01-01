import Su2Block.Mean
import Su2Construction.WickRule

/-! Precision sC in the original ordered Berezin convention. Dimension is 12 per coarse cell. The proof fixes the phase by congruence rather than a choice of determinant square root. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open ActualU2VacuumSign ExteriorAlgebra

theorem slots_twice (n : ℕ) : slotCount n = 2 * (6 * n^4) := by
  unfold slotCount
  ring

theorem ordered_scale (A : Op n) (s : ℂ) :
    orderedMatrix (s • A) = s • orderedMatrix A := rfl

variable [NeZero n]

theorem pf_precision (e : Even n) {s : ℝ} (hs : 0 < s) :
    pfaffianOrdered (slotCount n) (orderedMatrix ((s:ℂ) • charge (n:=n))) =
      (s:ℂ)^(6*n^4) := by
  let d : ℂ := (Real.sqrt s : ℂ)
  have hd : d^2 = (s:ℂ) := by rw [show d = _ from rfl,← Complex.ofReal_pow,Real.sq_sqrt hs.le]
  let A := orderedMatrix (charge (n:=n))
  have h := pf_congr_even (slotCount_even n) A (d • 1)
  rw [Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul,← sq,hd,Matrix.det_smul,Matrix.det_one,
    Fintype.card_fin,mul_one] at h
  dsimp only [A] at h
  rw [charge_orientation e,mul_one] at h
  rw [ordered_scale,h,slots_twice,pow_mul,hd]

def gaussian (n : ℕ) [NeZero n] (s : ℝ) : Ket (Slot n) :=
  liftAlternating fun k =>
    (alternatingWord (orderedMatrix ((s:ℂ) • charge (n:=n))) k).compLinearMap (slotMap n)

theorem gaussian_read {k : ℕ} (s : ℝ) (f : Fin k → Test (Slot n)) :
    gaussian n s (blade f) =
      orderedWord (slotCount n) k (orderedMatrix ((s:ℂ) • charge (n:=n))) (orderRows f) := by
  rw [gaussian,blade,liftAlternating_apply_ιMulti]
  rfl

theorem gaussian_empty (e : Even n) {s : ℝ} (hs : 0 < s) :
    gaussian n s 1 = (s:ℂ)^(6*n^4) := by
  let f : Fin 0 → Test (Slot n) := fun i => i.elim0
  rw [← blade_nil f,gaussian_read,← pf_precision e hs]
  unfold pfaffianOrdered
  congr 1
  funext i
  exact Fin.elim0 i

end XuGap.Su2Construction.Block
end
