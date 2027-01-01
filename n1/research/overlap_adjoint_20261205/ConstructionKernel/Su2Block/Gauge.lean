import Su2Block.GaugeTree
import Su2Block.Mean

/-! Covariance of the full physical mean under every fine gauge transformation. Root transformations act on the retained fields. -/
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

open SeaRoots ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01 ActualU1BlockShiftU01

theorem frame_prod (g h : Frames n) : frame (g * h) = frame g * frame h := by
  rw [frame,frame,frame,blockShift_mul]
  simp only [Pi.mul_apply,Equiv.refl_trans,Equiv.refl_apply,adjoint_mul,fiberColor_mul]

def constantCells (h : Frames n) : Frames (n*3) := fun y => h ((cells n).symm y).1

theorem collapse_frame (h : Frames n) : collapse n * frame (constantCells h) = frame h * collapse n := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type (α₁:=Site (n*3)) (α₂:=Fin 4 × Fin 3),
    Fintype.sum_prod_type (α₁:=Site n) (α₂:=Fin 4 × Fin 3)]
  rw [Fintype.sum_eq_single j.1,Fintype.sum_eq_single i.1]
  · simp only [Fintype.sum_prod_type,frame_entry,collapse,home,Prod.ext_iff,constantCells]
    by_cases he : i.1 = ((cells n).symm j.1).1
    · simp [he,ite_and,mul_ite,ite_mul,mul_comm]
    simp only [Prod.ext_iff] at he
    simp [he]
  · intro x hx
    simp [frame_entry,hx]
  intro y hy
  simp [frame_entry,hy.symm]

theorem average_gauge [NeZero n] (g : Frames (n*3)) (U : Config (n*3)) :
    average (SeaRoots.gauge g U) * frame g = frame (roots g) * average U := by
  have h : transport (SeaRoots.gauge g U) * g = constantCells (roots g) * transport U := by
    funext y
    rw [Pi.mul_apply,transport_gauge,mul_assoc,inv_mul_cancel,mul_one]
    rfl
  rw [average,average,Matrix.mul_assoc,← frame_prod,h,frame_prod,← Matrix.mul_assoc,
    collapse_frame,Matrix.mul_assoc]

theorem mean_gauge [NeZero n] (g : Frames (n*3)) (U : Config (n*3)) :
    mean (SeaRoots.gauge g U) * frame g = frame (roots g) * mean U := by
  rw [mean,mean,Matrix.smul_mul,Matrix.mul_smul,average_gauge]

end XuGap.Su2Construction.Block
end
