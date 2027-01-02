import ExactContacts.GaugeProjection

/-!
# Partial traces with the lattice colour slots still present
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable (g : Site n → SU2) (A : Config n)

def colorSlice (D : Op n) (x : Site n) (i : Fin 4) (y : Site n) (j : Fin 4) :
    Matrix (Fin 3) (Fin 3) ℂ := fun k l => D (x,i,k) (y,j,l)

omit [NeZero n] in
section
variable (D H : Op n) (x y : Site n) (i j : Fin 4)

theorem gauge_entry (k l : Fin 3) :
    gaugeMatrix g (x,i,k) (y,j,l) =
      if y = x then if i = j then adMatrix (g x) k l else 0 else 0 := by
  simp [gaugeMatrix,blockShift,fiberColor,Matrix.kronecker,Matrix.kroneckerMap,
    Matrix.one_apply,ite_mul]

theorem slice_left : colorSlice (gaugeMatrix g * D) x i y j =
    adMatrix (g x) * colorSlice D x i y j := by
  ext k l
  simp [colorSlice,Matrix.mul_apply,Slot,Fintype.sum_prod_type,gauge_entry,ite_mul]

theorem slice_right : colorSlice (D * gaugeMatrix g) x i y j =
    colorSlice D x i y j * adMatrix (g y) := by
  ext k l
  simp [colorSlice,Matrix.mul_apply,Slot,Fintype.sum_prod_type,gauge_entry,mul_ite]

theorem slice_conj : colorSlice (gaugeConj g D) x i y j =
    adMatrix (g x) * colorSlice D x i y j * star (adMatrix (g y)) := by
  rw [gaugeConj_apply,← gauge_inverse,slice_right,slice_left,Pi.inv_apply,adjoint_inverse]

theorem slice_trace : (colorSlice (gaugeConj g D) x i x i).trace =
    (colorSlice D x i x i).trace := by
  rw [slice_conj,Matrix.trace_mul_cycle,adjoint_unitaryL,one_mul]

theorem slice_product :
    (colorSlice (gaugeConj g D) x i y j * colorSlice (gaugeConj g H) y j x i).trace =
    (colorSlice D x i y j * colorSlice H y j x i).trace := by
  rw [slice_conj,slice_conj,← mul_assoc,← mul_assoc,
    mul_assoc _ (star (adMatrix (g y))),adjoint_unitaryL,mul_one,Matrix.trace_mul_cycle,
    ← mul_assoc,adjoint_unitaryL,one_mul]

end

end ExactContacts.Marked
